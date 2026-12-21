#!/usr/bin/python3
"""Locate code references (ADRP-based xrefs) to exposure-related strings and
constants in a camera HAL lib, with disassembly context around each site.

Usage: python3 analyze_hal.py <lib.so>
"""
import bisect
import struct
import sys

from capstone import CS_ARCH_ARM64, CS_MODE_ARM, Cs
from capstone.arm64_const import (
    ARM64_OP_IMM, ARM64_OP_MEM, ARM64_OP_REG, ARM64_SFT_INVALID,
)
from elftools.elf.elffile import ELFFile

TARGET_PATTERNS = [
    b'LongExposureShot camIndex',
    b'sendFastShotControlIntent',
    b'vendorExposureTimeRange is wrong',
    b'sensorInfoExposureTimeRange',
    b'exposureTimeRange',
    b'exposureTable',
    b'updateCaptureMode',
    b'translateControlDynamicShotHint',
    b'requestCaptureInternal',
    b'convertMetaToShot',
    b'sendCaptureIntent',
    b'checkZslFrame',
    b'refFrame info',
    b'samsungcamera',
    b'isSamsungCamera',
    b'zsl-like capture mode',
    b'filterNoneOISCaptureMode',
    b'samsung.android.control.shootingMode',
    b'shootingMode',
    b'NORMAL_ONLY',
    b'OIS_ONLY',
]
# File offsets of the exposure range constants found in camera.s5e8835.so:
# 166667 / 10000000000 (vendor range) and 30000 / 100000000 (public range)
TARGET_OFFSETS = [
    0x1566f8, 0x156838, 0x156848, 0x156960, 0x156968,
    0x156970, 0x156978, 0x156d78, 0x156f48, 0x157288,
]
# Exposure-shaped ns values materialized in code (mov/movk); a clamp compare
# must build one of these in a register first
VALUE_TARGETS = {30000, 166667, 1000000, 10000000, 100000000, 10000000000,
                 200000000, 1000000000, 30000000, 100001}

STORE_OFFSETS = {0x202, 0x3ac}

FUNCTION_PATTERNS = [
    b'sendFastShotControlIntent',
    b'updateCaptureMode',
    b'requestCaptureInternal',
    b'translateControlDynamicShotHint',
    b'filterNoneOISCaptureMode',
    b'shootingMode',
]
FUNC_BODY_BYTES = 0x400

DUMP_SYMBOL_PATTERNS = [b'requestCaptureInternal', b'RequestCaptureInternal',
                       b'onSetSessionParameter', b'createInternal']
DUMP_SIZE = 0x2800
CALLER_SYMBOL = (
    '_ZN26VendorCaptureFrameSelector24onRequestCaptureInternalER5Frame'
)
SYMBOL_PATTERNS = [b'Selector', b'FrameKeeper']

CONTEXT_BEFORE = 208
CONTEXT_AFTER = 96

# Instructions that do not write their first operand
NO_WRITE_FIRST = {
    'str', 'strb', 'strh', 'stur', 'sturb', 'sturh', 'stp', 'stnp', 'stxr',
    'stlxr', 'stlxp', 'stxp', 'cmp', 'cmn', 'tst', 'ccmp', 'ccmn', 'b', 'bl',
    'cbz', 'cbnz', 'tbz', 'tbnz', 'ret', 'br', 'blr', 'nop', 'svc', 'msr',
    'mrs', 'sys', 'dsb', 'dmb', 'isb', 'paciasp', 'autiasp', 'bti', 'yield',
    'wfe', 'wfi', 'sev', 'sevl', 'clrex', 'sb',
}


def build_plt_map(elf, data):
    rela = elf.get_section_by_name('.rela.plt')
    dynsym = elf.get_section_by_name('.dynsym')
    plt = elf.get_section_by_name('.plt')
    if rela is None or dynsym is None or plt is None:
        return {}
    got2name = {r['r_offset']: dynsym.get_symbol(r['r_info_sym']).name
                for r in rela.iter_relocations()}
    name2addr = {}
    for i in range(dynsym.num_symbols()):
        sym = dynsym.get_symbol(i)
        if sym['st_value']:
            name2addr.setdefault(sym.name, sym['st_value'])
    md = Cs(CS_ARCH_ARM64, CS_MODE_ARM)
    md.detail = True
    body = data[plt['sh_offset']:plt['sh_offset'] + plt['sh_size']]
    plt_map = {}
    regs = {}
    stub = 0
    for ins in md.disasm(body, plt['sh_addr']):
        ops = ins.operands
        if ins.mnemonic == 'adrp':
            stub = ins.address
            regs[ops[0].reg] = ops[1].imm
        elif (ins.mnemonic == 'add' and len(ops) == 3
              and ops[1].type == ARM64_OP_REG
              and ops[2].type == ARM64_OP_IMM
              and ops[1].reg in regs):
            regs[ops[0].reg] = regs[ops[1].reg] + ops[2].imm
        elif ins.mnemonic == 'ldr' and ops[1].type == ARM64_OP_MEM:
            base = regs.get(ops[1].mem.base)
            if base is not None:
                name = got2name.get(base + ops[1].mem.disp)
                if name in name2addr:
                    plt_map[stub] = name2addr[name]
    return plt_map


def load(path):
    with open(path, 'rb') as f:
        data = f.read()
    with open(path, 'rb') as f:
        elf = ELFFile(f)
        sections = [
            (s.name, s['sh_addr'], s['sh_offset'], s['sh_size'],
             s['sh_flags'], s['sh_type'])
            for s in elf.iter_sections()
        ]
        funcs = []
        for sect in elf.iter_sections():
            if sect['sh_type'] not in ('SHT_SYMTAB', 'SHT_DYNSYM'):
                continue
            for sym in sect.iter_symbols():
                if sym['st_info']['type'] == 'STT_FUNC' and sym['st_value']:
                    funcs.append((sym['st_value'], sym['st_size'], sym.name))
        funcs.sort()
        plt_map = build_plt_map(elf, data)
    return data, sections, funcs, plt_map


def make_off_to_va(sections):
    def off_to_va(off):
        for name, addr, soff, size, flags, stype in sections:
            if stype != 'SHT_NOBITS' and soff <= off < soff + size:
                return addr + off - soff, name
        return None, None
    return off_to_va


def make_floor_func(funcs):
    addrs = [f[0] for f in funcs]

    def floor_func(addr):
        i = bisect.bisect_right(addrs, addr) - 1
        while i >= 0:
            v, sz, name = funcs[i]
            if v <= addr and (sz == 0 or addr < v + sz):
                return name, v
            if addr - v > 0x100000:
                break
            i -= 1
        return '<unknown>', None
    return floor_func


def string_start(data, idx):
    """Walks back from a pattern match to the start of the C string."""
    while idx > 0 and 0x20 <= data[idx - 1] <= 0x7e:
        idx -= 1
    return idx


def collect_targets(data, sections, off_to_va):
    targets = {}
    for pat in TARGET_PATTERNS:
        idx = 0
        while True:
            i = data.find(pat, idx)
            if i < 0:
                break
            # Code references the start of the whole string, not the match
            for pos in (string_start(data, i), i):
                va, sec = off_to_va(pos)
                if va is not None:
                    targets[va] = f'string {pat.decode(errors="replace")!r} ({sec})'
            idx = i + 1
    for off in TARGET_OFFSETS:
        va, sec = off_to_va(off)
        if va is None:
            continue
        raw4 = struct.unpack_from('<I', data, off)[0]
        raw8 = struct.unpack_from('<Q', data, off)[0]
        targets[va] = (
            f'const file:{hex(off)} ({sec}) va:{hex(va)} '
            f'value32:{raw4} value64:{raw8}'
        )
    # Follow pointer tables: any 8-byte slot in the file holding a target
    # address (e.g. .data.rel.ro log/tag tables) becomes a target too
    for va in list(targets):
        label = targets[va]
        slot = struct.pack('<Q', va)
        idx = 0
        while True:
            i = data.find(slot, idx)
            if i < 0:
                break
            slot_va, sec = off_to_va(i)
            if slot_va is not None:
                targets[slot_va] = f'ptr[{hex(va)}] -> {label}'
            idx = i + 1
    return targets


def scan(data, sections, targets, floor_func):
    md = Cs(CS_ARCH_ARM64, CS_MODE_ARM)
    md.detail = True
    md.skipdata = True

    xrefs = {va: [] for va in targets}
    bl_map = {}
    values = {}
    branches = []
    imm_sites = {}
    stores = []

    def check(t, addr):
        if t in targets:
            xrefs[t].append(addr)

    for name, addr, off, size, flags, stype in sections:
        if not (flags & 0x4):  # SHF_EXECINSTR
            continue
        for ins in md.disasm(data[off:off + size], addr):
            ops = ins.operands
            if ins.mnemonic == 'adrp' and len(ops) == 2 and ops[1].type == ARM64_OP_IMM:
                imm = ops[1].imm
                values[ops[0].reg] = sorted({
                    imm & ~0xFFF,
                    (ins.address & ~0xFFF) + imm,
                })
                continue

            if (ins.mnemonic in ('mov', 'movz', 'movk')
                    and len(ops) == 2 and ops[1].type == ARM64_OP_IMM):
                sh = (ops[1].shift.value
                      if ops[1].shift.type != ARM64_SFT_INVALID else 0)
                imm = ops[1].imm << sh
                if ins.mnemonic == 'movk':
                    tracked = values.get(ops[0].reg)
                    if tracked:
                        mask = 0xFFFF << sh
                        values[ops[0].reg] = [(v & ~mask) | imm
                                              for v in tracked]
                    else:
                        values.pop(ops[0].reg, None)
                else:
                    values[ops[0].reg] = [imm]
                for v in values.get(ops[0].reg, []):
                    if v in VALUE_TARGETS:
                        sites = imm_sites.setdefault(v, [])
                        if ins.address not in sites:
                            sites.append(ins.address)
                continue

            if ins.mnemonic == 'bl' and ops and ops[0].type == ARM64_OP_IMM:
                bl_map.setdefault(ops[0].imm, []).append(ins.address)

            if (ins.mnemonic == 'b' or ins.mnemonic.startswith('b.')
                    or ins.mnemonic in ('cbz', 'cbnz', 'tbz', 'tbnz')):
                if ops and ops[-1].type == ARM64_OP_IMM:
                    branches.append((ins.address, ins.mnemonic, ops[-1].imm))

            if (ins.mnemonic in ('str', 'strb', 'strh', 'stur', 'sturb', 'sturh')
                    and len(ops) == 2 and ops[1].type == ARM64_OP_MEM
                    and ops[1].mem.disp in STORE_OFFSETS):
                stores.append((ins.address, ins.mnemonic, ops[1].mem.disp))

            if (ins.mnemonic in ('add', 'sub') and len(ops) == 3
                    and ops[1].type == ARM64_OP_REG
                    and ops[2].type == ARM64_OP_IMM):
                tracked = values.get(ops[1].reg)
                if tracked:
                    step = ops[2].imm if ins.mnemonic == 'add' else -ops[2].imm
                    results = [v + step for v in tracked]
                    for t in results:
                        check(t, ins.address)
                        if t in VALUE_TARGETS:
                            sites = imm_sites.setdefault(t, [])
                            if ins.address not in sites:
                                sites.append(ins.address)
                    values[ops[0].reg] = results
                else:
                    values.pop(ops[0].reg, None)
                continue

            if ins.mnemonic in ('ldr', 'ldur') and len(ops) == 2:
                if ops[1].type == ARM64_OP_MEM:
                    rn = ins.reg_name(ops[0].reg) or ''
                    width = (16 if rn.startswith(('q', 'v'))
                             else 4 if rn.startswith('w') else 8)
                    deltas = (0,) if width <= 8 else range(0, width, 4)
                    for v in values.get(ops[1].mem.base, []):
                        for delta in deltas:
                            check(v + ops[1].mem.disp + delta, ins.address)
                elif ops[1].type == ARM64_OP_IMM:
                    check(ops[1].imm, ins.address)
                    poff = va_to_off(sections, ops[1].imm)
                    if poff is not None and poff + 8 <= len(data):
                        for width in (4, 8):
                            lit = struct.unpack_from(
                                '<I' if width == 4 else '<Q',
                                data, poff)[0]
                            if lit in VALUE_TARGETS:
                                sites = imm_sites.setdefault(lit, [])
                                if ins.address not in sites:
                                    sites.append(ins.address)
                values.pop(ops[0].reg, None)
                continue

            if (ins.mnemonic in ('ldp', 'ldpsw') and len(ops) == 3
                    and ops[2].type == ARM64_OP_MEM):
                for v in values.get(ops[2].mem.base, []):
                    base = v + ops[2].mem.disp
                    check(base, ins.address)
                    check(base + 4, ins.address)
                    check(base + 8, ins.address)
                values.pop(ops[0].reg, None)
                if ops[1].type == ARM64_OP_REG:
                    values.pop(ops[1].reg, None)
                continue

            if (ops and ops[0].type == ARM64_OP_REG
                    and ins.mnemonic not in NO_WRITE_FIRST):
                values.pop(ops[0].reg, None)
    return xrefs, bl_map, branches, imm_sites, stores


def va_to_off(sections, va):
    for name, addr, soff, size, flags, stype in sections:
        if stype != 'SHT_NOBITS' and addr <= va < addr + size:
            return soff + va - addr
    return None


def find_func_start(data, sections, off_to_va, va, limit=0x20000):
    off = va_to_off(sections, va)
    if off is None:
        return None
    i = off & ~3
    end = max(0, off - limit)
    while i >= end:
        w = struct.unpack_from('<I', data, i)[0]
        if (w & 0xFFC07FFF) == 0xA9807BFD:
            start_va, _ = off_to_va(i)
            return start_va
        i -= 4
    return None


def dump_context(data, sections, md, va, floor_func,
                 before=CONTEXT_BEFORE, after=CONTEXT_AFTER):
    off = va_to_off(sections, va)
    if off is None:
        return []
    start_off = max(0, off - before)
    start_va = va - (off - start_off)
    lines = []
    for ins in md.disasm(data[start_off:off + after], start_va):
        marker = '  <<' if ins.address == va else ''
        func_at, _ = floor_func(ins.address)
        lines.append(
            f'    {hex(ins.address)} ({func_at}): '
            f'{ins.mnemonic} {ins.op_str}{marker}'
        )
        if ins.address > va + after:
            break
    return lines


def find_callers(bl_map, plt_map, v):
    return sorted(set(bl_map.get(v, [])) | {
        src for tgt, srcs in bl_map.items()
        if plt_map.get(tgt) == v for src in srcs
    })


def print_entries(data, sections, md, site, branches, floor_func,
                  indent='   '):
    entries = sorted(
        (b for b in branches if 0 <= site - b[2] <= 0x400),
        key=lambda b: site - b[2],
    )[:6]
    if not entries:
        return
    print(f'{indent}entry branches into block:')
    for baddr, bm, btgt in entries:
        print(f'{indent} {hex(baddr)}: {bm} -> {hex(btgt)}')
        for line in dump_context(data, sections, md, baddr, floor_func,
                                 before=96, after=12):
            print(line)


def main():
    if len(sys.argv) != 2:
        print(__doc__)
        return 1
    path = sys.argv[1]
    data, sections, funcs, plt_map = load(path)
    off_to_va = make_off_to_va(sections)
    floor_func = make_floor_func(funcs)
    targets = collect_targets(data, sections, off_to_va)
    xrefs, bl_map, branches, imm_sites, stores = scan(
        data, sections, targets, floor_func)

    md = Cs(CS_ARCH_ARM64, CS_MODE_ARM)
    md.detail = True
    md.skipdata = True

    print(f'# Xref analysis: {path}')
    print(f'targets: {len(targets)}, functions: {len(funcs)}')
    print()

    reported_funcs = {}
    for va in sorted(targets):
        print(f'== {targets[va]} @ {hex(va)}')
        sites = xrefs[va]
        if not sites:
            print('   (no ADRP xrefs found)')
            print()
            continue
        for site in sites:
            fname, faddr = floor_func(site)
            print(f'   xref at {hex(site)} in {fname}'
                  + (f' ({hex(faddr)})' if faddr else ''))
            if faddr is not None:
                reported_funcs.setdefault(faddr, fname)
            for line in dump_context(data, sections, md, site, floor_func):
                print(line)
            if any(k in targets[va] for k in
                   ('LongExposureShot', 'exposureTable', 'exposureTimeRange',
                    'updateCaptureMode', 'translateControlDynamicShotHint',
                    'requestCaptureInternal', 'zsl-like', 'shootingMode',
                    'NORMAL_ONLY')):
                print_entries(data, sections, md, site, branches, floor_func)
        print()

    if imm_sites:
        print('# Materialized exposure constants')
        for val in sorted(imm_sites):
            all_sites = imm_sites[val]
            shown = all_sites[:12]
            print(f'== imm {val} ({len(all_sites)} sites, '
                  f'showing {len(shown)})')
            for site in shown:
                fname, faddr = floor_func(site)
                print(f'   at {hex(site)} in {fname}')
                if faddr is not None:
                    reported_funcs.setdefault(faddr, fname)
                for line in dump_context(
                        data, sections, md, site, floor_func,
                        before=96, after=56):
                    print(line)
                print_entries(data, sections, md, site, branches,
                              floor_func, indent='   ')
            print()

    if stores:
        print('# Stores to flag offset 0x202')
        for site, mnem, disp in stores[:40]:
            fname, _ = floor_func(site)
            print(f'   {hex(site)} ({fname}): {mnem} disp={hex(disp)}')
            for line in dump_context(data, sections, md, site, floor_func,
                                     before=96, after=32):
                print(line)
            print()
        if len(stores) > 40:
            print(f'   ... {len(stores) - 40} more sites omitted')
        print()

    print('# Function starts and callers')
    for pat in FUNCTION_PATTERNS:
        key = pat.decode()
        sites = sorted(
            site
            for va in targets
            if key in targets[va]
            for site in xrefs[va]
        )
        if not sites:
            print(f'== {key}: no xrefs')
            print()
            continue
        start = find_func_start(data, sections, off_to_va, sites[0])
        print(f'== {key}: min xref {hex(sites[0])}, func start '
              f'{hex(start) if start else "?"}')
        if start is None:
            print()
            continue
        callers = find_callers(bl_map, plt_map, start)
        if not callers:
            callers = sorted(t for t in bl_map if start < t < start + 0x20)
        for c in callers:
            fname, _ = floor_func(c)
            print(f'   caller {hex(c)} ({fname})')
            for line in dump_context(data, sections, md, c, floor_func,
                                     before=200, after=16):
                print(line)
        if pat == b'sendFastShotControlIntent':
            print('   body:')
            for line in dump_context(data, sections, md, start, floor_func,
                                     before=0, after=FUNC_BODY_BYTES):
                print(line)
        print()

    print(f'# Callers of {CALLER_SYMBOL}')
    sel = next((f for f in funcs if f[2] == CALLER_SYMBOL), None)
    if sel:
        v, sz, _ = sel
        end = v + (sz or DUMP_SIZE)
        sites = sorted(
            {src for tgt, srcs in bl_map.items() if v <= tgt < end
             for src in srcs}
            | {b[0] for b in branches if v <= b[2] < end}
        )
        print(f'   range {hex(v)}-{hex(end)}, {len(sites)} sites')
        for site in sites:
            fname, _ = floor_func(site)
            print(f'   {hex(site)} ({fname})')
            for line in dump_context(data, sections, md, site, floor_func,
                                     before=176, after=16):
                print(line)
        print()

    print('# Symbol body dumps')
    for v, sz, name in funcs:
        if not any(p.decode() in name for p in DUMP_SYMBOL_PATTERNS):
            continue
        size = min(sz or DUMP_SIZE, DUMP_SIZE)
        print(f'== {name} @ {hex(v)} size {hex(sz)} dump {hex(size)}')
        for line in dump_context(data, sections, md, v, floor_func,
                                 before=0, after=size):
            print(line)
        print()

    print('# Symbols matching Selector/FrameKeeper')
    matched = [f for f in funcs
               if any(p.decode() in f[2] for p in SYMBOL_PATTERNS)]
    for v, sz, name in matched:
        print(f'   {hex(v)} {hex(sz)} {name}')
    print()

    mset = {v for v, _, _ in matched}
    print(f'# Selector symbol callers (plt={len(plt_map)}, '
          f'bl&plt={len(set(bl_map) & set(plt_map))}, '
          f'matched-in-plt={sum(1 for x in plt_map.values() if x in mset)})')
    for v, sz, name in matched:
        callers = find_callers(bl_map, plt_map, v)
        if not callers:
            continue
        print(f'== {name} @ {hex(v)}: {len(callers)} callers')
        for c in callers[:6]:
            fname, _ = floor_func(c)
            print(f'   {hex(c)} ({fname})')
            for line in dump_context(data, sections, md, c, floor_func,
                                     before=200, after=16):
                print(line)
        if len(callers) > 6:
            print('   more: ' + ' '.join(hex(c) for c in callers[6:]))
        print()

    print('# Callers of functions that reference targets')
    for faddr, fname in sorted(reported_funcs.items(), key=lambda x: x[1]):
        callers = sorted(set(
            floor_func(src)[0] for src in find_callers(bl_map, plt_map, faddr)
        ))
        if callers:
            print(f'   {fname} ({hex(faddr)}) <- {", ".join(callers)}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
