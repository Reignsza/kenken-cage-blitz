"""KenKen / Calcudoku batch solver (Make.fun "KenKen Cage Blitz").

Reads /input/<id>.in (or $MAKEFUN_INPUT_DIR), writes /output/<id>.out
(or $MAKEFUN_OUTPUT_DIR); stdin data is solved instead (sample check).
Input: T, then per puzzle 'N K' and K cage lines 'OP TARGET M r0 c0 ...'.
Output: T lines of N*N digits, row-major.  Stdlib only, no network.

Every graded file is a fresh process, so compile time counts: the code
is kept lean and the two-cell partner-mask tables are built with a few
big-int operations instead of large literals.  _PLUS_T[t][mask] (likewise
_SLASH_T, _PROD_T) is the mask of values that can partner a cell whose
domain is mask in a two-cell cage of target t: for each value v, the
partner mask of the singleton {v} is multiplied by a pattern int whose
byte at position mask is 1 exactly when mask contains v, and the
products are OR-ed, giving one byte per domain mask.

Larger cages are enumerated once per distinct (N, op, target, conflict
pattern) and cached, with big-int support masks for arc consistency;
size-4/5 cages are enumerated only when the estimated combination
count is small, otherwise bound filtering is used.  Rows/columns use
assignment queues plus a hidden-single sweep.  Search is MRV with
degree tie-break and least-constraining values; if a node budget is
exceeded the puzzle is rebuilt with full enumeration for size>=3
cages and resolved without a budget, so the result is always exact.
"""

import os, sys
from math import comb, isqrt

# _BI[mask]: index of the sole bit; _MINV/_MAXV[mask]: min/max value;
# _DIG[mask]: digit character for a singleton mask.
_BI = b'\x00\x00\x01\x00\x02\x00\x00\x00\x03\x00\x00\x00\x00\x00\x00\x00\x04\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x05\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x06\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x07\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00'
_MINV = b'\x00\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x05\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x06\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x05\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x07\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x05\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x06\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x05\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x08\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x05\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x06\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x05\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x07\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x05\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x06\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01\x05\x01\x02\x01\x03\x01\x02\x01\x04\x01\x02\x01\x03\x01\x02\x01'
_MAXV = b'\x00\x01\x02\x02\x03\x03\x03\x03\x04\x04\x04\x04\x04\x04\x04\x04\x05\x05\x05\x05\x05\x05\x05\x05\x05\x05\x05\x05\x05\x05\x05\x05\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x06\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x07\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08\x08'
_DIG = '\x0012\x003\x00\x00\x004\x00\x00\x00\x00\x00\x00\x005\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x006\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x007\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x008\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00'

_P = [int.from_bytes((b"\x00" * (1 << v) + b"\x01" * (1 << v))
                     * (256 >> (v + 1)), "little") for v in range(8)]


def _partner(singles):
    t = 0
    for v in range(8):
        s = singles[v]
        if s:
            t |= s * _P[v]
    return t.to_bytes(256, "little")


_PLUS_T = [None, None] + [_partner(
    [1 << (t - v - 1) if 1 <= t - v <= 8 else 0 for v in range(1, 9)])
    for t in range(2, 17)]
_SLASH_T = [None] + [_partner(
    [((1 << (v * t - 1)) if v * t <= 8 else 0)
     | ((1 << (v // t - 1)) if v % t == 0 else 0) for v in range(1, 9)])
    for t in range(1, 9)]
_PROD_T = [_partner(
    [1 << (t // v - 1) if t and t % v == 0 and t // v <= 8 else 0
     for v in range(1, 9)]) for t in range(65)]
del _P, _partner
_OPTRANS = bytes.maketrans(b"+-*/=", b"12345")

_init2_cache = {}
_cache = {}
_units_cache = {}
_full_cache = {}
_divmask_cache = {}


def _count_plus(n, m, target):
    # tuples of 1..n summing to target, inclusion-exclusion
    s = target - m
    if s < 0 or s > m * (n - 1):
        return 0
    return sum(((-1) ** j) * comb(m, j) * comb(s - j * n + m - 1, m - 1)
               for j in range(s // n + 1))


def _gen(n, op, target, conf, force=False):
    """(support, all_mask, init) or None for loose cage.

    op codes from parsing: 1='+', 2='-', 3='*', 4='/', 5='='.
    conf packs m in bits 30+ and per-position conflict masks in 5-bit fields.
    """
    m = conf >> 30
    if m >= 4 and not force:
        if op == 1:
            est = _count_plus(n, m, target)
        else:
            dm = _divmask(target)
            est = (dm & ((1 << n) - 1)).bit_count() ** (m - 1)
        if est > 16 or est == 0:
            return None
    support = [[0] * n for _ in range(m)]
    vals = [0] * m
    cap = 6000
    bit = 1
    cnt = 0

    if m == 3 and op == 1:
        c1, c2 = (conf >> 5) & 31, (conf >> 10) & 31
        s0, s1, s2 = support
        for a in range(max(1, target - 2 * n), min(n, target - 2) + 1):
            blo = target - a - n
            bhi = target - a - 1
            if blo < 1:
                blo = 1
            if bhi > n:
                bhi = n
            for b in range(blo, bhi + 1):
                if c1 and a == b:
                    continue
                c = target - a - b
                if c2 & 1 and c == a:
                    continue
                if c2 & 2 and c == b:
                    continue
                s0[a - 1] |= bit
                s1[b - 1] |= bit
                s2[c - 1] |= bit
                bit <<= 1
                cnt += 1
    elif m == 3 and op == 3:
        c1, c2 = (conf >> 5) & 31, (conf >> 10) & 31
        s0, s1, s2 = support
        for a in range(1, n + 1):
            if target % a:
                continue
            t2 = target // a
            for b in range(1, n + 1):
                if c1 and a == b:
                    continue
                if t2 % b:
                    continue
                c = t2 // b
                if c > n:
                    continue
                if c2 & 1 and c == a:
                    continue
                if c2 & 2 and c == b:
                    continue
                s0[a - 1] |= bit
                s1[b - 1] |= bit
                s2[c - 1] |= bit
                bit <<= 1
                cnt += 1
    else:
        conflicts = [(conf >> (i * 5)) & 31 for i in range(m)]
        cand = [v for v in range(1, n + 1) if target % v == 0] if op == 3 else None

        def rec(i, acc):
            nonlocal bit, cnt
            if cnt > cap:
                return
            if i == m:
                if acc == target:
                    for p in range(m):
                        support[p][vals[p] - 1] |= bit
                    bit <<= 1
                    cnt += 1
                return
            rem = m - i - 1
            conf_i = conflicts[i]
            if op == 1:
                lo = max(1, target - acc - rem * n)
                hi = min(n, target - acc - rem)
                rng = range(lo, hi + 1)
            else:
                rng = cand
            for v in rng:
                na = acc + v if op == 1 else acc * v
                if op == 3 and (na > target or target % na
                                or na * n ** rem < target):
                    continue
                c = conf_i
                bad = False
                while c:
                    lsb = c & -c
                    if vals[lsb.bit_length() - 1] == v:
                        bad = True
                        break
                    c ^= lsb
                if bad:
                    continue
                vals[i] = v
                rec(i + 1, na)
        rec(0, 0 if op == 1 else 1)
    if not cnt or cnt > cap:
        return None
    init = []
    for p in range(m):
        mask = 0
        sup = support[p]
        for v in range(n):
            if sup[v]:
                mask |= 1 << v
        init.append(mask)
    return (support, bit - 1, init)


def _divmask(target):
    dm = _divmask_cache.get(target)
    if dm is None:
        dm = 0
        for v in range(1, 9):
            if target % v == 0:
                dm |= 1 << (v - 1)
        _divmask_cache[target] = dm
    return dm


def _loose_init(n, op, target, m):
    if op == 1:
        lo = max(1, target - (m - 1) * n)
        hi = min(n, target - (m - 1))
        return ((1 << hi) - 1) ^ ((1 << (lo - 1)) - 1) if lo <= hi else 0
    lo = -(-target // (n ** (m - 1)))
    mask = _divmask(target) & ((1 << n) - 1)
    return mask & ~((1 << (lo - 1)) - 1) if lo > 1 else mask


def _units(n):
    u = _units_cache.get(n)
    if u is None:
        units = [tuple(r * n + c for c in range(n)) for r in range(n)]
        units += [tuple(r * n + c for r in range(n)) for c in range(n)]
        peers = [tuple([r * n + k for k in range(n) if k != c]
                       + [k * n + c for k in range(n) if k != r])
                 for r in range(n) for c in range(n)]
        u = (units, peers)
        _units_cache[n] = u
    return u


class _Solver:
    __slots__ = ("n", "full", "cells", "sup", "allm", "loose", "cage_of",
                 "units", "nodes", "peers", "budget", "initm", "exceeded")

    def __init__(self, n, cells_l, sup_l, allm_l, loose_l, cage_of,
                 init_l, budget=60):
        self.n = n
        self.full = (1 << n) - 1
        self.cells = cells_l
        self.sup = sup_l
        self.allm = allm_l
        self.loose = loose_l
        self.cage_of = cage_of
        self.initm = init_l
        u = _units_cache.get(n)
        if u is None:
            u = _units(n)
        self.units, self.peers = u
        self.nodes = 0
        self.budget = budget
        self.exceeded = False

    def solve(self, dom):
        viable = list(self.allm)
        assign_q = [i for i, d in enumerate(dom) if d & (d - 1) == 0]
        if not self.propagate(dom, viable, assign_q, ()):
            return None
        return self._search(dom, viable)

    def propagate(self, dom, viable, assign_q, seed_cages):
        full = self.full
        cage_of = self.cage_of
        units = self.units
        all_cells = self.cells
        all_sup = self.sup
        all_loose = self.loose
        all_init = self.initm
        divmask = _divmask_cache
        PLUS = _PLUS_T
        SLASH = _SLASH_T
        PROD = _PROD_T
        peers = self.peers
        BI = _BI
        MINV = _MINV
        MAXV = _MAXV
        cage_q = list(seed_cages)
        aq_append = assign_q.append
        cq_append = cage_q.append
        aq_pop = assign_q.pop
        cq_pop = cage_q.pop
        in_cage = bytearray(len(all_cells))
        for ci in cage_q:
            in_cage[ci] = 1

        while True:
            while assign_q or cage_q:
                while assign_q:
                    i = aq_pop()
                    bit = dom[i]
                    if bit & (bit - 1):
                        continue
                    for p in peers[i]:
                        d = dom[p]
                        if d & bit:
                            nd = d & ~bit
                            if nd == 0:
                                return False
                            dom[p] = nd
                            ci = cage_of[p]
                            if ci >= 0 and not in_cage[ci]:
                                in_cage[ci] = 1
                                cq_append(ci)
                            if nd & (nd - 1) == 0:
                                aq_append(p)
                while cage_q:
                    ci = cq_pop()
                    in_cage[ci] = 0
                    cells = all_cells[ci]
                    sup = all_sup[ci]
                    if type(sup) is int:
                        op, target = all_loose[ci]
                        i0, i1 = cells
                        d0 = dom[i0]
                        d1 = dom[i1]
                        if op == 2:
                            keep0 = d0 & (((d1 >> target) | (d1 << target)) & full)
                            keep1 = d1 & (((d0 >> target) | (d0 << target)) & full)
                        elif op == 1:
                            tab = PLUS[target]
                            keep0 = d0 & tab[d1]
                            keep1 = d1 & tab[d0]
                        elif op == 3:
                            tab = PROD[target]
                            keep0 = d0 & tab[d1]
                            keep1 = d1 & tab[d0]
                        else:
                            tab = SLASH[target]
                            keep0 = d0 & tab[d1]
                            keep1 = d1 & tab[d0]
                        if keep0 == 0 or keep1 == 0:
                            return False
                        if keep0 != d0:
                            dom[i0] = keep0
                            if keep0 & (keep0 - 1) == 0:
                                aq_append(i0)
                        if keep1 != d1:
                            dom[i1] = keep1
                            if keep1 & (keep1 - 1) == 0:
                                aq_append(i1)
                        continue
                    if sup is None:
                        op, target = all_loose[ci]
                        if op == 1:
                            smin = 0
                            smax = 0
                            all_single = True
                            for i in cells:
                                d = dom[i]
                                if d & (d - 1):
                                    all_single = False
                                smin += MINV[d]
                                smax += MAXV[d]
                            if all_single:
                                if smin != target:
                                    return False
                                continue
                            for i in cells:
                                d = dom[i]
                                if d & (d - 1) == 0:
                                    continue
                                lo = target - (smax - MAXV[d])
                                hi = target - (smin - MINV[d])
                                if lo < 1:
                                    lo = 1
                                if hi > 8:
                                    hi = 8
                                keep = d & (((1 << hi) - 1) ^ ((1 << (lo - 1)) - 1)) if lo <= hi else 0
                                if keep == 0:
                                    return False
                                if keep != d:
                                    dom[i] = keep
                                    if keep & (keep - 1) == 0:
                                        aq_append(i)
                        else:
                            pmin = 1
                            pmax = 1
                            all_single = True
                            for i in cells:
                                d = dom[i]
                                if d & (d - 1):
                                    all_single = False
                                pmin *= MINV[d]
                                pmax *= MAXV[d]
                            if all_single:
                                if pmin != target:
                                    return False
                                continue
                            dm = divmask.get(target)
                            if dm is None:
                                dm = 0
                                for v in range(1, 9):
                                    if target % v == 0:
                                        dm |= 1 << (v - 1)
                                divmask[target] = dm
                            for i in cells:
                                d = dom[i]
                                if d & (d - 1) == 0:
                                    continue
                                omin = pmin // MINV[d]
                                omax = pmax // MAXV[d]
                                lo = -(-target // omax) if omax else 9
                                hi = target // omin if omin else 0
                                if lo < 1:
                                    lo = 1
                                if hi > 8:
                                    hi = 8
                                keep = d & dm & (((1 << hi) - 1) ^ ((1 << (lo - 1)) - 1)) if lo <= hi else 0
                                if keep == 0:
                                    return False
                                if keep != d:
                                    dom[i] = keep
                                    if keep & (keep - 1) == 0:
                                        aq_append(i)
                        continue
                    vmask = viable[ci]
                    initm = all_init[ci]
                    for pos in range(len(cells)):
                        d = dom[cells[pos]]
                        if d == initm[pos]:
                            continue
                        s = sup[pos]
                        if d & (d - 1) == 0:
                            vmask &= s[BI[d]]
                        else:
                            allowed = 0
                            while d:
                                lsb = d & -d
                                allowed |= s[BI[lsb]]
                                d ^= lsb
                            vmask &= allowed
                        if not vmask:
                            return False
                    if vmask == viable[ci]:
                        continue
                    viable[ci] = vmask
                    for i, s in zip(cells, sup):
                        d = dom[i]
                        if d & (d - 1) == 0:
                            continue
                        keep = 0
                        dd = d
                        while dd:
                            lsb = dd & -dd
                            if s[BI[lsb]] & vmask:
                                keep |= lsb
                            dd ^= lsb
                        if keep == 0:
                            return False
                        if keep != d:
                            dom[i] = keep
                            if keep & (keep - 1) == 0:
                                aq_append(i)
            # hidden-single sweep
            found = False
            for unit in units:
                seen = 0
                twice = 0
                for i in unit:
                    d = dom[i]
                    twice |= seen & d
                    seen |= d
                if seen != full:
                    return False
                singles = seen & ~twice
                if singles:
                    for i in unit:
                        d = dom[i]
                        sbit = d & singles
                        if sbit and d != sbit:
                            if sbit & (sbit - 1):
                                return False
                            dom[i] = sbit
                            ci = cage_of[i]
                            if ci >= 0 and not in_cage[ci]:
                                in_cage[ci] = 1
                                cq_append(ci)
                            aq_append(i)
                            found = True
            if not found:
                return True

    def _leaf_ok(self, dom):
        # Exact check of cages not enumerated (two-cell and loose);
        # enumerated cages are already exact via their support masks.
        for ci, (op, target) in enumerate(self.loose):
            if not op:
                continue
            vals = [dom[i].bit_length() for i in self.cells[ci]]
            if op == 1:
                ok = sum(vals) == target
            elif op == 3:
                p = 1
                for v in vals:
                    p *= v
                ok = p == target
            elif op == 2:
                ok = abs(vals[0] - vals[1]) == target
            else:
                ok = max(vals) == target * min(vals)
            if not ok:
                return False
        return True

    def _search(self, dom, viable):
        self.nodes += 1
        if self.nodes > self.budget:
            self.exceeded = True
            return None
        best = -1
        best_cnt = 99
        cands = []
        for i, d in enumerate(dom):
            if d & (d - 1):
                cnt = d.bit_count()
                if cnt < best_cnt:
                    best_cnt = cnt
                    cands = [i]
                elif cnt == best_cnt:
                    cands.append(i)
        best_deg = -1
        for i in cands:
            deg = 0
            for p in self.peers[i]:
                if dom[p] & (dom[p] - 1):
                    deg += 1
            if deg > best_deg:
                best_deg = deg
                best = i
        if best == -1:
            return dom if self._leaf_ok(dom) else None
        d = dom[best]
        vals = []
        peers_b = self.peers[best]
        while d:
            lsb = d & -d
            d ^= lsb
            pc = 0
            pc2 = 0
            for p in peers_b:
                dp = dom[p]
                if dp & lsb:
                    pc += 1
                    if dp.bit_count() == 2:
                        pc2 += 1
            vals.append(((pc2, pc), lsb))
        vals.sort()
        for _s, lsb in vals:
            nd = dom[:]
            nd[best] = lsb
            nv = viable[:]
            ci = self.cage_of[best]
            seed = (ci,) if ci >= 0 else ()
            if self.propagate(nd, nv, [best], seed):
                sol = self._search(nd, nv)
                if sol is not None:
                    return sol
                if self.exceeded:
                    return None
        return None


def solve_text(data):
    if isinstance(data, str):
        data = data.encode()
    data = data.removeprefix(b"\xef\xbb\xbf").translate(_OPTRANS)
    ints = list(map(int, data.split()))
    if not ints:
        return ""
    pos = 0
    t = ints[pos]
    pos += 1
    out = []
    cache = _cache
    for _ in range(t):
        n = ints[pos]
        k = ints[pos + 1]
        pos += 2
        full = (1 << n) - 1
        dom = [full] * (n * n)
        cells_l = []
        sup_l = []
        allm_l = []
        loose_l = []
        init_l = []
        cage_of = [-1] * (n * n)
        specs = []
        cells_append = cells_l.append
        sup_append = sup_l.append
        allm_append = allm_l.append
        loose_append = loose_l.append
        init_append = init_l.append
        specs_append = specs.append
        ci = 0
        for _ in range(k):
            op = ints[pos]
            target = ints[pos + 1]
            m = ints[pos + 2]
            pos += 3
            if m == 1:
                dom[ints[pos] * n + ints[pos + 1]] = 1 << (target - 1)
                pos += 2
                continue
            if m == 2:
                r0, c0, r1, c1 = ints[pos:pos + 4]
                pos += 4
                cells = (r0 * n + c0, r1 * n + c1)
                conf = (2 << 30) | ((r0 == r1 or c0 == c1) << 5)
            elif m == 3:
                r0, c0, r1, c1, r2, c2 = ints[pos:pos + 6]
                pos += 6
                cells = (r0 * n + c0, r1 * n + c1, r2 * n + c2)
                conf = (3 << 30) | ((r0 == r1 or c0 == c1) << 5) \
                    | (((r0 == r2 or c0 == c2)
                        | ((r1 == r2 or c1 == c2) << 1)) << 10)
            else:
                cells = []
                rs = []
                cs = []
                for _ in range(m):
                    r = ints[pos]
                    c = ints[pos + 1]
                    pos += 2
                    rs.append(r)
                    cs.append(c)
                    cells.append(r * n + c)
                cells = tuple(cells)
                conf = m << 30
                for i in range(m):
                    cm = 0
                    ri = rs[i]
                    cci = cs[i]
                    for j in range(i):
                        if rs[j] == ri or cs[j] == cci:
                            cm |= 1 << j
                    conf |= cm << (i * 5)
            if m == 2:
                c1 = (conf >> 5) & 31
                ikey = (n << 12) | (op << 9) | (target << 1) | c1
                im = _init2_cache.get(ikey)
                if im is None:
                    if op == 1:
                        im = _PLUS_T[target][full]
                        if c1 and target % 2 == 0:
                            im &= ~(1 << (target // 2 - 1))
                    elif op == 2:
                        im = ((full >> target) | (full << target)) & full
                    elif op == 4:
                        im = _SLASH_T[target][full] if not (c1 and target == 1) else 0
                    else:
                        im = _PROD_T[target][full]
                        if c1:
                            v = isqrt(target)
                            if v * v == target:
                                im &= ~(1 << (v - 1))
                    _init2_cache[ikey] = im
                dom[cells[0]] &= im
                dom[cells[1]] &= im
                sup_append(op)
                allm_append(0)
                loose_append((op, target))
                init_append(c1)
                cells_append(cells)
                cage_of[cells[0]] = ci
                cage_of[cells[1]] = ci
                ci += 1
                continue
            key = conf | (target << 33) | (op << 52) | (n << 55)
            try:
                data_c = cache[key]
            except KeyError:
                data_c = _gen(n, op, target, conf)
                cache[key] = data_c
            if data_c is None:
                mask = _loose_init(n, op, target, m)
                for i in cells:
                    dom[i] &= mask
                sup_append(None)
                allm_append(0)
                loose_append((op, target))
                init_append(None)
            else:
                for cell, im in zip(cells, data_c[2]):
                    dom[cell] &= im
                sup_append(data_c[0])
                allm_append(data_c[1])
                loose_append((0, 0))
                init_append(data_c[2])
            cells_append(cells)
            specs_append((ci, op, target, cells, conf))
            for i in cells:
                cage_of[i] = ci
            ci += 1
        solver = _Solver(n, cells_l, sup_l, allm_l, loose_l, cage_of,
                         init_l)
        sol = solver.solve(dom[:])
        if solver.exceeded:
            # Rebuild with full combination enumeration for size>=3 cages
            # (two-cell cages are already exact) and resolve without a
            # node budget: exact, and bounds the loose-filtering tail.
            sup2, allm2, loose2, init2 = (sup_l[:], allm_l[:],
                                          loose_l[:], init_l[:])
            for ci, op, target, cells, conf in specs:
                key = conf | (target << 33) | (op << 52) | (n << 55)
                try:
                    data_c = _full_cache[key]
                except KeyError:
                    data_c = _gen(n, op, target, conf, True)
                    _full_cache[key] = data_c
                if data_c is None:
                    sup2[ci] = None
                    allm2[ci] = 0
                    loose2[ci] = (op, target)
                    init2[ci] = None
                else:
                    sup2[ci] = data_c[0]
                    allm2[ci] = data_c[1]
                    loose2[ci] = (0, 0)
                    init2[ci] = data_c[2]
            solver = _Solver(n, cells_l, sup2, allm2, loose2, cage_of,
                             init2, 10 ** 9)
            sol = solver.solve(dom[:])
        out.append("".join(map(_DIG.__getitem__, sol)))
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    inp = os.environ.get("MAKEFUN_INPUT_DIR")
    data = b"" if inp else sys.stdin.buffer.read()
    if data.strip():
        sys.stdout.write(solve_text(data))
    else:
        inp = inp or "/input"
        names = (sorted(f for f in os.listdir(inp) if f.endswith(".in"))
                 if os.path.isdir(inp) else [])
        if names:
            out = os.environ.get("MAKEFUN_OUTPUT_DIR", "/output")
            os.makedirs(out, exist_ok=True)
            for name in names:
                with open(os.path.join(inp, name), "rb") as fh:
                    result = solve_text(fh.read())
                with open(os.path.join(out, name[:-3] + ".out"), "w") as fh:
                    fh.write(result)
