"""KenKen / Calcudoku batch solver (Make.fun "KenKen Cage Blitz").

Graded mode: reads /input/<id>.in, writes /output/<id>.out.  If stdin has
data it is solved instead (the brief's local sample check).  Input: T, then
per puzzle 'N K' and K cage lines 'OP TARGET M r0 c0 ...'.  Output: T lines
of N*N digits, row-major.  Python standard library only, no network.

Speed strategy (least CPU time):
  * parsing is done in C: op characters are replaced by numeric codes with
    bytes.replace, then one map(int, split) converts every token;
  * two-cell cages use closed-form bit-mask arc consistency (partner-mask
    transform tables for '+' and '/', shifts for '-', divisor checks for
    '*'), so no combinations are generated for them at all;
  * larger cage combinations are generated once per distinct (N, op,
    target, row/column conflict pattern) and cached across the batch;
    size-4/5 cages are only enumerated when an estimated combination
    count is small, otherwise arithmetic bound filtering is used;
  * cage arc-consistency uses precomputed big-int support masks, so
    filtering a cage is a few C-level AND/OR operations, and a cage whose
    viable-combination mask did not change is skipped;
  * rows/columns use assignment queues with direct peer elimination plus a
    hidden-single sweep when the queues drain (no per-unit rescans);
  * search is MRV cell branching, ties broken by unresolved-peer degree,
    values ordered least-constraining first (fewest binary peers, then
    fewest peers, containing the value).  If a puzzle ever exceeds a node budget,
    it is rebuilt with full combination enumeration for every cage, and if
    that still explodes, exact cage-combination branching finishes it, so
    the output is always a valid grid.
"""

import os
import sys

_BI = [0] * 256
for _i in range(8):
    _BI[1 << _i] = _i
_MINV = [0] * 256
_MAXV = [0] * 256
for _m in range(1, 256):
    _MINV[_m] = (_m & -_m).bit_length()
    _MAXV[_m] = _m.bit_length()
_DIG = [""] * 256
for _i in range(8):
    _DIG[1 << _i] = str(_i + 1)

_REV8 = [0] * 256
for _m in range(256):
    _r = 0
    _x = _m
    for _ in range(8):
        _r = (_r << 1) | (_x & 1)
        _x >>= 1
    _REV8[_m] = _r
_PLUS_T = [None] * 17
for _t in range(2, 17):
    if _t <= 9:
        _PLUS_T[_t] = [_REV8[_m] >> (9 - _t) for _m in range(256)]
    else:
        _PLUS_T[_t] = [(_REV8[_m] << (_t - 9)) & 255 for _m in range(256)]
_SLASH_T = [None] * 9
for _t in range(1, 9):
    _tab = []
    for _m in range(256):
        _keep = 0
        for _v in range(1, 9):
            if (_v * _t <= 8 and _m >> (_v * _t - 1)) & 1 or (_v % _t == 0 and _m >> (_v // _t - 1)) & 1:
                _keep |= 1 << (_v - 1)
        _tab.append(_keep)
    _SLASH_T[_t] = _tab
_init2_cache = {}
_COMB = [[1] * 65 for _ in range(65)]
for _n in range(2, 65):
    for _k in range(1, _n):
        _COMB[_n][_k] = _COMB[_n - 1][_k - 1] + _COMB[_n - 1][_k]
_cache = {}
_units_cache = {}
_full_cache = {}


def _count_plus(n, m, target):
    # tuples of 1..n summing to target, inclusion-exclusion
    S = target - m
    if S < 0 or S > m * (n - 1):
        return 0
    total = 0
    j = 0
    while j * n <= S:
        term = _COMB[m][j] * _COMB[S - j * n + m - 1][m - 1]
        total += term if j % 2 == 0 else -term
        j += 1
    return total


def _gen(n, op, target, conf, force=False):
    """(combos, support, all_mask, init) or None for loose cage.

    op codes from parsing: 1='+', 2='-', 3='*', 4='/', 5='='.
    conf packs m in bits 25+ and per-position conflict masks in 5-bit fields.
    """
    m = conf >> 25
    if m >= 4 and not force:
        if op == 1:
            est = _count_plus(n, m, target)
        else:
            d = 0
            for v in range(1, n + 1):
                if target % v == 0:
                    d += 1
            est = d ** (m - 1)
        if est > 16 or est == 0:
            return None
    combos = []
    support = [[0] * n for _ in range(m)]
    vals = [0] * m
    cap = 6000
    bit = 1

    if m == 2:
        c1 = (conf >> 5) & 31
        s0, s1 = support
        app = combos.append
        if op == 1:
            lo = target - n
            if lo < 1:
                lo = 1
            hi = target - 1
            if hi > n:
                hi = n
            for a in range(lo, hi + 1):
                b = target - a
                if c1 and a == b:
                    continue
                s0[a - 1] |= bit
                s1[b - 1] |= bit
                bit <<= 1
                app((a - 1) | ((b - 1) << 3))
        elif op == 2:
            for a in range(1, n + 1):
                b = a + target
                if b <= n and not (c1 and a == b):
                    s0[a - 1] |= bit
                    s1[b - 1] |= bit
                    bit <<= 1
                    app((a - 1) | ((b - 1) << 3))
                b = a - target
                if b >= 1 and not (c1 and a == b):
                    s0[a - 1] |= bit
                    s1[b - 1] |= bit
                    bit <<= 1
                    app((a - 1) | ((b - 1) << 3))
        elif op == 3:
            for a in range(1, n + 1):
                if target % a == 0:
                    b = target // a
                    if b <= n and not (c1 and a == b):
                        s0[a - 1] |= bit
                        s1[b - 1] |= bit
                        bit <<= 1
                        app((a - 1) | ((b - 1) << 3))
        else:
            for a in range(1, n + 1):
                b = a * target
                if b <= n and not (c1 and a == b):
                    s0[a - 1] |= bit
                    s1[b - 1] |= bit
                    bit <<= 1
                    app((a - 1) | ((b - 1) << 3))
                if target > 1 and a % target == 0:
                    b = a // target
                    if not (c1 and a == b):
                        s0[a - 1] |= bit
                        s1[b - 1] |= bit
                        bit <<= 1
                        app((a - 1) | ((b - 1) << 3))
    elif m == 3 and op == 1:
        c1 = (conf >> 5) & 31
        c2 = (conf >> 10) & 31
        s0, s1, s2 = support
        for a in range(1, n + 1):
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
                combos.append((a - 1) | ((b - 1) << 3) | ((c - 1) << 6))
    elif m == 3 and op == 3:
        c1 = (conf >> 5) & 31
        c2 = (conf >> 10) & 31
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
                combos.append((a - 1) | ((b - 1) << 3) | ((c - 1) << 6))
    elif op == 1:
        conflicts = [(conf >> (i * 5)) & 31 for i in range(m)]

        def rec(i, acc):
            if len(combos) > cap:
                return
            if i == m:
                if acc == target:
                    b = 1 << len(combos)
                    code = 0
                    for p in range(m):
                        v = vals[p]
                        support[p][v - 1] |= b
                        code |= (v - 1) << (3 * p)
                    combos.append(code)
                return
            rem = m - i - 1
            lo = target - acc - rem * n
            hi = target - acc - rem
            if lo < 1:
                lo = 1
            if hi > n:
                hi = n
            conf_i = conflicts[i]
            for v in range(lo, hi + 1):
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
                rec(i + 1, acc + v)
        rec(0, 0)
    else:
        conflicts = [(conf >> (i * 5)) & 31 for i in range(m)]
        cand = [v for v in range(1, n + 1) if target % v == 0]

        def rec(i, acc):
            if len(combos) > cap:
                return
            if i == m:
                if acc == target:
                    b = 1 << len(combos)
                    code = 0
                    for p in range(m):
                        v = vals[p]
                        support[p][v - 1] |= b
                        code |= (v - 1) << (3 * p)
                    combos.append(code)
                return
            rem = m - i - 1
            conf_i = conflicts[i]
            max_rest = n ** rem
            for v in cand:
                na = acc * v
                if na > target or target % na or na * max_rest < target:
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
        rec(0, 1)
    if not combos or len(combos) > cap:
        return None
    init = []
    for p in range(m):
        mask = 0
        sup = support[p]
        for v in range(n):
            if sup[v]:
                mask |= 1 << v
        init.append(mask)
    return (combos, support, (1 << len(combos)) - 1, init)


def _loose_init(n, op, target, m):
    if op == 1:
        lo = target - (m - 1) * n
        hi = target - (m - 1)
        if lo < 1:
            lo = 1
        if hi > n:
            hi = n
        if lo > hi:
            return 0
        return ((1 << hi) - 1) ^ ((1 << (lo - 1)) - 1)
    mask = 0
    rest = n ** (m - 1)
    for v in range(1, n + 1):
        if target % v == 0 and v * rest >= target:
            mask |= 1 << (v - 1)
    return mask


def _units(n):
    u = _units_cache.get(n)
    if u is None:
        units = []
        for r in range(n):
            units.append(tuple(r * n + c for c in range(n)))
        for c in range(n):
            units.append(tuple(r * n + c for r in range(n)))
        u1 = [i // n for i in range(n * n)]
        u2 = [n + i % n for i in range(n * n)]
        peers = []
        for r in range(n):
            for c in range(n):
                peers.append(tuple(
                    [r * n + k for k in range(n) if k != c] +
                    [k * n + c for k in range(n) if k != r]))
        u = (units, u1, u2, peers)
        _units_cache[n] = u
    return u


class _Solver:
    __slots__ = ("n", "full", "cells", "sup", "allm", "loose", "cage_of",
                 "units", "u1", "u2", "nodes", "divmask", "peers", "budget",
                 "combos", "initm",
                 "exceeded")

    def __init__(self, n, cells_l, sup_l, allm_l, loose_l, cage_of,
                 combos_l=None, init_l=None):
        self.n = n
        self.full = (1 << n) - 1
        self.cells = cells_l
        self.sup = sup_l
        self.allm = allm_l
        self.loose = loose_l
        self.cage_of = cage_of
        self.combos = combos_l
        self.initm = init_l
        self.units, self.u1, self.u2, self.peers = _units(n)
        self.nodes = 0
        self.budget = 200
        self.exceeded = False
        self.divmask = {}
        for op, target in loose_l:
            if op == 3 and target not in self.divmask:
                mask = 0
                for v in range(1, n + 1):
                    if target % v == 0:
                        mask |= 1 << (v - 1)
                self.divmask[target] = mask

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
        all_allm = self.allm
        all_loose = self.loose
        all_init = self.initm
        divmask = self.divmask
        peers = self.peers
        BI = _BI
        MINV = _MINV
        MAXV = _MAXV
        cage_q = list(seed_cages)
        in_cage = bytearray(len(all_cells))
        for ci in cage_q:
            in_cage[ci] = 1

        while True:
            while assign_q or cage_q:
                while assign_q:
                    i = assign_q.pop()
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
                                cage_q.append(ci)
                            if nd & (nd - 1) == 0:
                                assign_q.append(p)
                while cage_q:
                    ci = cage_q.pop()
                    in_cage[ci] = 0
                    cells = all_cells[ci]
                    sup = all_sup[ci]
                    if type(sup) is int:
                        op, target = all_loose[ci]
                        i0, i1 = cells
                        d0 = dom[i0]
                        d1 = dom[i1]
                        if op == 1:
                            tab = _PLUS_T[target]
                            keep0 = d0 & tab[d1]
                            keep1 = d1 & tab[d0]
                            if all_init[ci] and target % 2 == 0:
                                bitv = 1 << (target // 2 - 1)
                                if d1 == bitv:
                                    keep0 &= ~bitv
                                if d0 == bitv:
                                    keep1 &= ~bitv
                        elif op == 2:
                            if target == 0:
                                if all_init[ci]:
                                    return False
                                continue
                            keep0 = d0 & (((d1 >> target) | (d1 << target)) & full)
                            keep1 = d1 & (((d0 >> target) | (d0 << target)) & full)
                        elif op == 4:
                            if target == 1:
                                if all_init[ci]:
                                    return False
                                continue
                            tab = _SLASH_T[target]
                            keep0 = d0 & (tab[d1] & full)
                            keep1 = d1 & (tab[d0] & full)
                        else:
                            keep0 = 0
                            dd = d0
                            while dd:
                                lsb = dd & -dd
                                dd ^= lsb
                                v = BI[lsb] + 1
                                if target % v == 0:
                                    u = target // v
                                    if u <= 8 and (d1 >> (u - 1)) & 1 and not (all_init[ci] and u == v and d1 == lsb):
                                        keep0 |= lsb
                            keep1 = 0
                            dd = d1
                            while dd:
                                lsb = dd & -dd
                                dd ^= lsb
                                v = BI[lsb] + 1
                                if target % v == 0:
                                    u = target // v
                                    if u <= 8 and (d0 >> (u - 1)) & 1 and not (all_init[ci] and u == v and d0 == lsb):
                                        keep1 |= lsb
                        if keep0 == 0 or keep1 == 0:
                            return False
                        if keep0 != d0:
                            dom[i0] = keep0
                            if keep0 & (keep0 - 1) == 0:
                                assign_q.append(i0)
                        if keep1 != d1:
                            dom[i1] = keep1
                            if keep1 & (keep1 - 1) == 0:
                                assign_q.append(i1)
                        continue
                    if sup is None:
                        op, target = all_loose[ci]
                        smin = 0
                        smax = 0
                        pmin = 1
                        pmax = 1
                        all_single = True
                        for i in cells:
                            d = dom[i]
                            if d & (d - 1):
                                all_single = False
                            mn = MINV[d]
                            mx = MAXV[d]
                            smin += mn
                            smax += mx
                            pmin *= mn
                            pmax *= mx
                        if all_single:
                            if op == 1:
                                if smin != target:
                                    return False
                            elif pmin != target:
                                return False
                            continue
                        if op == 1:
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
                                        assign_q.append(i)
                        else:
                            dm = divmask[target]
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
                                        assign_q.append(i)
                        continue
                    vmask = all_allm[ci]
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
                                assign_q.append(i)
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
                                cage_q.append(ci)
                            assign_q.append(i)
                            found = True
            if not found:
                return True

    def _search(self, dom, viable):
        self.nodes += 1
        if self.nodes > self.budget:
            self.exceeded = True
            return None
        best = -1
        best_cnt = 99
        best_deg = -1
        for i, d in enumerate(dom):
            if d & (d - 1):
                cnt = d.bit_count()
                if cnt <= best_cnt:
                    deg = 0
                    for p in self.peers[i]:
                        if dom[p] & (dom[p] - 1):
                            deg += 1
                    if cnt < best_cnt or deg > best_deg:
                        best_cnt = cnt
                        best = i
                        best_deg = deg
        if best == -1:
            for ci, (op, target) in enumerate(self.loose):
                if op == 1:
                    if sum(dom[i].bit_length() for i in self.cells[ci]) != target:
                        return None
                elif op == 3:
                    p = 1
                    for i in self.cells[ci]:
                        p *= dom[i].bit_length()
                    if p != target:
                        return None
                elif op == 2:
                    a, b = (dom[i].bit_length() for i in self.cells[ci])
                    if abs(a - b) != target:
                        return None
                elif op == 4:
                    a, b = (dom[i].bit_length() for i in self.cells[ci])
                    if max(a, b) != target * min(a, b):
                        return None
            return dom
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
        vals.sort(reverse=False)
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


    def solve_cages(self, dom):
        viable = list(self.allm)
        assign_q = [i for i, d in enumerate(dom) if d & (d - 1) == 0]
        if not self.propagate(dom, viable, assign_q, ()):
            return None
        return self._search_cages(dom, viable)

    def _search_cages(self, dom, viable):
        best_ci = -1
        best_cnt = None
        for ci in range(len(self.cells)):
            if self.sup[ci] is None:
                continue
            cnt = viable[ci].bit_count()
            if cnt == 0:
                return None
            if cnt > 1 and (best_cnt is None or cnt < best_cnt):
                best_ci, best_cnt = ci, cnt
                if cnt == 2:
                    break
        if best_ci == -1:
            # all enumerated cages fixed; MRV on remaining cells
            best = -1
            best_cnt2 = 99
            for i, d in enumerate(dom):
                if d & (d - 1):
                    cnt = d.bit_count()
                    if cnt < best_cnt2:
                        best_cnt2, best = cnt, i
            if best == -1:
                for ci, (op, target) in enumerate(self.loose):
                    if op == 1:
                        if sum(dom[i].bit_length()
                               for i in self.cells[ci]) != target:
                            return None
                    elif op == 3:
                        p = 1
                        for i in self.cells[ci]:
                            p *= dom[i].bit_length()
                        if p != target:
                            return None
                return dom
            d = dom[best]
            while d:
                lsb = d & -d
                d ^= lsb
                nd = dom[:]
                nd[best] = lsb
                nv = viable[:]
                ci = self.cage_of[best]
                seed = (ci,) if ci >= 0 else ()
                if self.propagate(nd, nv, [best], seed):
                    sol = self._search_cages(nd, nv)
                    if sol is not None:
                        return sol
            return None
        cells = self.cells[best_ci]
        combos = self.combos[best_ci]
        vmask = viable[best_ci]
        while vmask:
            lsb = vmask & -vmask
            vmask ^= lsb
            code = combos[lsb.bit_length() - 1]
            nd = dom[:]
            ok = True
            for pos, i in enumerate(cells):
                bit = 1 << ((code >> (3 * pos)) & 7)
                if not nd[i] & bit:
                    ok = False
                    break
                nd[i] = bit
            if not ok:
                continue
            nv = viable[:]
            if self.propagate(nd, nv, list(cells), (best_ci,)):
                sol = self._search_cages(nd, nv)
                if sol is not None:
                    return sol
        return None


def solve_text(data):
    if isinstance(data, str):
        data = data.encode()
    data = (data.replace(b'+', b'1').replace(b'-', b'2')
            .replace(b'*', b'3').replace(b'/', b'4')
            .replace(b'=', b'5'))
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
        combos_l = []
        init_l = []
        cage_of = [-1] * (n * n)
        specs = []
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
                conf = (2 << 25) | ((1 if r0 == r1 or c0 == c1 else 0) << 5)
            elif m == 3:
                r0, c0, r1, c1, r2, c2 = ints[pos:pos + 6]
                pos += 6
                cells = (r0 * n + c0, r1 * n + c1, r2 * n + c2)
                conf = (3 << 25) \
                    | ((1 if r0 == r1 or c0 == c1 else 0) << 5) \
                    | (((1 if r0 == r2 or c0 == c2 else 0)
                        | (2 if r1 == r2 or c1 == c2 else 0)) << 10)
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
                conf = m << 25
                for i in range(m):
                    cm = 0
                    ri = rs[i]
                    cci = cs[i]
                    for j in range(i):
                        if rs[j] == ri or cs[j] == cci:
                            cm |= 1 << j
                    conf |= cm << (i * 5)
            if m == 2 and (op != 1 or target <= 16) and (op != 4 or target <= 8):
                c1 = (conf >> 5) & 31
                ikey = (n << 12) | (op << 9) | (target << 1) | c1
                im = _init2_cache.get(ikey)
                if im is None:
                    if op == 1:
                        lo = target - n
                        if lo < 1:
                            lo = 1
                        hi = target - 1
                        if hi > n:
                            hi = n
                        mask = ((1 << hi) - 1) ^ ((1 << (lo - 1)) - 1) if lo <= hi else 0
                        if c1 and target % 2 == 0 and lo <= target // 2 <= hi:
                            mask &= ~(1 << (target // 2 - 1))
                        im = (mask, mask)
                    elif op == 2:
                        if target == 0:
                            mask = 0 if c1 else full
                        elif target >= n:
                            mask = 0
                        else:
                            mask = ((1 << (n - target)) - 1) | (full ^ ((1 << target) - 1))
                        im = (mask, mask)
                    elif op == 4:
                        mask = 0
                        for v in range(1, n + 1):
                            if v * target <= n or (target > 1 and v % target == 0):
                                mask |= 1 << (v - 1)
                        if c1 and target == 1:
                            mask = 0
                        im = (mask, mask)
                    else:
                        mask = 0
                        for v in range(1, n + 1):
                            if target % v == 0 and target // v <= n and not (c1 and v * v == target):
                                mask |= 1 << (v - 1)
                        im = (mask, mask)
                    _init2_cache[ikey] = im
                dom[cells[0]] &= im[0]
                dom[cells[1]] &= im[1]
                sup_l.append(op)
                allm_l.append(0)
                loose_l.append((op, target))
                combos_l.append(None)
                init_l.append(c1)
                cells_l.append(cells)
                specs.append((op, target, cells, conf))
                cage_of[cells[0]] = ci
                cage_of[cells[1]] = ci
                ci += 1
                continue
            key = conf | (target << 30) | (op << 46) | (n << 50)
            try:
                data_c = cache[key]
            except KeyError:
                data_c = _gen(n, op, target, conf)
                cache[key] = data_c
            if data_c is None:
                mask = _loose_init(n, op, target, m)
                for i in cells:
                    dom[i] &= mask
                sup_l.append(None)
                allm_l.append(0)
                loose_l.append((op, target))
                combos_l.append(None)
                init_l.append(None)
            else:
                for cell, im in zip(cells, data_c[3]):
                    dom[cell] &= im
                sup_l.append(data_c[1])
                allm_l.append(data_c[2])
                loose_l.append((0, 0))
                combos_l.append(data_c[0])
                init_l.append(data_c[3])
            cells_l.append(cells)
            specs.append((op, target, cells, conf))
            for i in cells:
                cage_of[i] = ci
            ci += 1
        solver = _Solver(n, cells_l, sup_l, allm_l, loose_l, cage_of,
                         combos_l, init_l)
        sol = solver.solve(dom[:])
        if solver.exceeded:
            # Rebuild this puzzle with full cage-combination enumeration
            # (stronger propagation) and resolve from scratch.
            dom2 = [full] * (n * n)
            for i, d in enumerate(dom):
                if d & (d - 1) == 0 and cage_of[i] == -1:
                    dom2[i] = d
            cells2, sup2, allm2, loose2, combos2, init2 = [], [], [], [], [], []
            for op, target, cells, conf in specs:
                key = conf | (target << 30) | (op << 46) | (n << 50)
                try:
                    data_c = _full_cache[key]
                except KeyError:
                    data_c = _gen(n, op, target, conf, True)
                    _full_cache[key] = data_c
                if data_c is None:
                    mask = _loose_init(n, op, target, len(cells))
                    for i in cells:
                        dom2[i] &= mask
                    sup2.append(None)
                    allm2.append(0)
                    loose2.append((op, target))
                    combos2.append(None)
                    init2.append(None)
                else:
                    for cell, im in zip(cells, data_c[3]):
                        dom2[cell] &= im
                    sup2.append(data_c[1])
                    allm2.append(data_c[2])
                    loose2.append((0, 0))
                    combos2.append(data_c[0])
                    init2.append(data_c[3])
                cells2.append(cells)
            solver2 = _Solver(n, cells2, sup2, allm2, loose2, cage_of,
                              combos2, init2)
            solver2.budget = 3000
            sol = solver2.solve(dom2[:])
            if solver2.exceeded:
                solver3 = _Solver(n, cells2, sup2, allm2, loose2, cage_of,
                                  combos2, init2)
                sol = solver3.solve_cages(dom2)
        out.append("".join(map(_DIG.__getitem__, sol)))
    return "\n".join(out) + "\n"


def main():
    data = sys.stdin.buffer.read()
    if data.strip():
        sys.stdout.write(solve_text(data))
        return
    if os.path.isdir("/input"):
        names = sorted(f for f in os.listdir("/input") if f.endswith(".in"))
        if names:
            os.makedirs("/output", exist_ok=True)
            for name in names:
                with open(os.path.join("/input", name), "rb") as fh:
                    result = solve_text(fh.read())
                with open(os.path.join("/output", name[:-3] + ".out"), "w") as fh:
                    fh.write(result)


if __name__ == "__main__":
    main()
