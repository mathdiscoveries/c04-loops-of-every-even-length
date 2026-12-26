#!/usr/bin/env python3
"""Hermetic exact replay of every computed number and table in
`c04-loops-of-every-even-length`.

Uses only the Python standard library and exact integer / Fraction arithmetic
(zero floats in any verification predicate; floats appear only for final display
formatting). Cross-checks `data/patterns.txt` row-by-row and emits all computed
manuscript numbers and Table 1 via `ouropen_emit`.
"""

from __future__ import annotations

# Standard Library
from collections import Counter, defaultdict
from fractions import Fraction
import hashlib
from pathlib import Path
import random

# First Party
from ouropen_emit import Emitter

DATA = Path('data')
PATTERNS_PATH = DATA / 'patterns.txt'


def format_tex_int(n: int) -> str:
    """Group digits in threes (`768{,}247`), including four-digit integers."""
    sign = '-' if n < 0 else ''
    return sign + f'{abs(n):,}'.replace(',', '{,}')


def format_tex_sci2(n: int) -> str:
    """Format a positive integer in 2-decimal LaTeX scientific notation."""
    s = str(abs(n))
    exp = len(s) - 1
    scaled = (abs(n) * 100 + (10**exp) // 2) // (10**exp)
    whole, frac = divmod(scaled, 100)
    if whole >= 10:
        whole //= 10
        frac //= 10
        exp += 1
    return f'{whole}.{frac:02d} \\times 10^{{{exp}}}'


class GroupedEmitter(Emitter):
    """Emitter whose integer values render with `format_tex_int`."""

    def emit(self, key, value, **kwargs):
        plain_int = isinstance(value, int) and not isinstance(value, bool)
        if plain_int and kwargs.get('tex') is None and not kwargs.get('fmt'):
            kwargs['tex'] = format_tex_int(value)
        return super().emit(key, value, **kwargs)


def v2(m: int) -> int:
    assert m > 0
    return (m & -m).bit_length() - 1


def step(a: int, b: int, c: int = 1):
    m = 2 * b + a + c
    k = v2(m)
    return b, m >> k, k


def walk(a: int, b: int, n: int, c: int = 1):
    terms = [a, b]
    ks = []
    for _ in range(n):
        a, b, k = step(a, b, c)
        terms.append(b)
        ks.append(k)
    return terms, ks


def loop_from(a: int, b: int, limit: int = 100000, c: int = 1):
    seen = {}
    terms = [a, b]
    for n in range(limit):
        pair = (terms[-2], terms[-1])
        if pair in seen:
            return terms[seen[pair]:n], seen[pair]
        seen[pair] = n
        terms.append(step(pair[0], pair[1], c)[1])
    raise RuntimeError(f'No repeat from ({a}, {b}) within {limit} steps')


def mat_mul_nk(k: int, q):
    a, b, c, d = q
    return (c << k, d << k, a + (c << 1), b + (d << 1))


def mat_mul(m1, m2):
    a1, b1, c1, d1 = m1
    a2, b2, c2, d2 = m2
    return (
        a1 * a2 + b1 * c2,
        a1 * b2 + b1 * d2,
        c1 * a2 + d1 * c2,
        c1 * b2 + d1 * d2,
    )


def trace_and_d(ks):
    q = (1, 0, 0, 1)
    for k in ks:
        q = mat_mul_nk(k, q)
    L = len(ks)
    S = sum(ks)
    tr = q[0] + q[3]
    D = (1 << S) - tr + (1 if L % 2 == 0 else -1)
    return S, tr, D, q


def indep_sets_cycle(L: int):
    assert L >= 2
    res = []

    def bt(idx: int, cur: list, has_zero: bool):
        if idx == L:
            res.append(tuple(cur))
            return
        bt(idx + 1, cur, has_zero)
        if (not cur or cur[-1] != idx - 1) and not (idx == L - 1 and has_zero):
            cur.append(idx)
            bt(idx + 1, cur, has_zero or (idx == 0))
            cur.pop()

    bt(0, [], False)
    return res


def indep_set_sum(ks):
    L = len(ks)
    sets = indep_sets_cycle(L)
    exps = Counter()
    total = 0
    for I in sets:
        e = L - 2 * len(I) + sum(ks[j] for j in I)
        exps[e] += 1
        total += 1 << e
    return len(sets), total, exps


def propagate_linear_closure(ks, c: int = 1):
    """Exact integer affine propagation x_n = (A_n a + B_n b + C_n) / 2^{e_n}."""
    prev = (1, 0, 0, 0)
    cur = (0, 1, 0, 0)
    for k in ks:
        pa, pb, pc, pe = prev
        ca, cb, cc, ce = cur
        # Align denominators to ce (since ce >= pe)
        shift = ce - pe
        num_a = 2 * ca + (pa << shift)
        num_b = 2 * cb + (pb << shift)
        num_c = 2 * cc + (pc << shift) + (c << ce)
        nxt = (num_a, num_b, num_c, ce + k)
        prev, cur = cur, nxt
    return prev, cur


def solve_cycle_eq(ks, c: int = 1):
    prev = (Fraction(1), Fraction(0), Fraction(0))
    cur = (Fraction(0), Fraction(1), Fraction(0))
    for k in ks:
        scale = Fraction(1, 1 << k)
        nxt = (
            (2 * cur[0] + prev[0]) * scale,
            (2 * cur[1] + prev[1]) * scale,
            (2 * cur[2] + prev[2] + c) * scale,
        )
        prev, cur = cur, nxt
    a1, b1, c1 = prev
    a2, b2, c2 = cur
    det = (a1 - 1) * (b2 - 1) - b1 * a2
    assert det != 0
    a = (-c1 * (b2 - 1) + b1 * c2) / det
    b = (-(a1 - 1) * c2 + a2 * c1) / det
    return a, b, det


def verify_cycle_pattern(ks, c: int = 1):
    a, b, _ = solve_cycle_eq(ks, c)
    if a.denominator != 1 or b.denominator != 1 or a <= 0 or b <= 0:
        return False, None
    ai, bi = int(a), int(b)
    if ai % 2 == 0 or bi % 2 == 0:
        return False, None
    terms, got = walk(ai, bi, len(ks), c)
    if got != list(ks) or terms[-2:] != [ai, bi]:
        return False, None
    return True, terms[:-2]


def is_primitive(ks) -> bool:
    L = len(ks)
    return all(ks != ks[d:] + ks[:d] for d in range(1, L) if L % d == 0)


def canonical_rotation(ks, terms):
    m = min(terms)
    idxs = [i for i, x in enumerate(terms) if x == m]
    best = None
    for i in idxs:
        rot = tuple(ks[i:]) + tuple(ks[:i])
        if best is None or rot < best:
            best = rot
    return best


def lucas(n: int) -> int:
    a, b = 2, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def exhaustive_unimodular_dfs_lastmax(L: int, smax: int):
    """Exact monotone-pruned unimodular DFS with k_L = max_j k_j symmetry breaking
    and newMax lower-bound pruning matching `C04EvenLoops/UnimodularCensus12.lean`."""
    tails = [(1, 0, 0, 1)]
    for _ in range(L):
        tails.append(mat_mul_nk(1, tails[-1]))

    found = []
    nodes = 0

    def dfs(q, s: int, cur_max: int, ks: list):
        nonlocal nodes
        nodes += 1
        left = L - len(ks)
        if left == 1:
            qa, qb, qc, qd = q
            denom = (1 << s) - qc
            if denom <= 0:
                return
            num = qb + (qd << 1)
            if num <= 0 or num % denom != 0:
                return
            ratio = num // denom
            if ratio >= 2 and (ratio & (ratio - 1)) == 0:
                k_last = ratio.bit_length() - 1
                if k_last >= cur_max and s + k_last <= smax:
                    found.append(tuple(ks) + (k_last,))
            return

        rem = left - 2
        tail = tails[rem]
        k = 1
        while True:
            new_max = k if k > cur_max else cur_max
            tot_best = s + k + rem + new_max
            if tot_best > smax:
                break
            nq = mat_mul_nk(k, q)
            u = mat_mul(tail, nq)
            tr_best = (u[2] << new_max) + u[1] + (u[3] << 1)
            if tr_best < (1 << tot_best):
                break
            ks.append(k)
            dfs(nq, s + k, new_max, ks)
            ks.pop()
            k += 1

    dfs((1, 0, 0, 1), 0, 1, [])
    return found, nodes


def main():
    e = GroupedEmitter()

    pat_bytes = PATTERNS_PATH.read_bytes()
    pat_sha = hashlib.sha256(pat_bytes).hexdigest()
    e.check('patterns_sha256', pat_sha == '26dd860e5b3ad702f747e1f1948d9817111a25c0135eb4a9a71c62b2e07452c4')

    # 1. Worked example (3, 5), four small loops, length-2 table, small-start census
    terms_35, ks_35 = walk(3, 5, 8, c=1)
    e.check('worked_3_5_terms', terms_35 == [3, 5, 7, 5, 9, 3, 1, 3, 1, 3])
    e.check('worked_3_5_ks', ks_35 == [1, 2, 1, 3, 4, 1, 3, 1])

    small_expected = [
        ('s1', (1, 1), 1, 2, 1),
        ('s2', (1, 3), 2, 4, 3),
        ('s54', (109, 615), 54, 91, 16638719030521076910129153),
        ('s29', (2199, 6667), 29, 48, 245020229631),
    ]
    small_canonical = set()
    small_stats = {}
    for tag, pair, exp_L, exp_S, exp_D in small_expected:
        cyc, pre = loop_from(pair[0], pair[1], c=1)
        e.check(f'small_{tag}_pure_cycle', pre == 0 and len(cyc) == exp_L)
        ks = [step(cyc[i], cyc[(i + 1) % exp_L], c=1)[2] for i in range(exp_L)]
        S, _tr, D, _ = trace_and_d(ks)
        e.check(f'small_{tag}_sd', S == exp_S and D == exp_D and (1 << S) > 3**exp_L and D > 0)
        small_canonical.add((exp_L, min(cyc)))
        small_stats[tag] = (cyc[0], cyc[1 % len(cyc)], S, D)

    s54_a, s54_b, s54_S, s54_D = small_stats['s54']
    s29_a, s29_b, s29_S, s29_D = small_stats['s29']
    e.emit('small54_a', s54_a)
    e.emit('small54_b', s54_b)
    e.emit('small54_S', s54_S)
    e.emit('small54_D', s54_D)
    e.emit('small29_a', s29_a)
    e.emit('small29_b', s29_b)
    e.emit('small29_S', s29_S)
    e.emit('small29_D', s29_D)

    l2_valid = []
    for k1 in range(1, 5):
        for k2 in range(1, 5):
            ok, terms = verify_cycle_pattern([k1, k2], c=1)
            if ok:
                l2_valid.append(((k1, k2), terms))
    e.check('l2_small_valid', [p for p, _ in l2_valid] == [(1, 3), (2, 2), (3, 1)])
    a14, b14, _ = solve_cycle_eq([1, 4], c=1)
    a12_neg, b12_neg, _ = solve_cycle_eq([1, 2], c=1)
    e.check('l2_rat_14', (a14, b14) == (Fraction(17, 11), Fraction(3, 11)))
    e.check('l2_rat_12', (a12_neg, b12_neg) == (Fraction(-5), Fraction(-3)))

    # Small-start odd-pair census <= 501 (251^2 = 63,001 pairs)
    census_bound = 501
    basin_counts = Counter()
    memo_basin = {}
    for x in range(1, census_bound + 1, 2):
        for y in range(1, census_bound + 1, 2):
            path = []
            seen_local = {}
            a, b = x, y
            while True:
                p = (a, b)
                if p in memo_basin:
                    res = memo_basin[p]
                    break
                if p in seen_local:
                    cyc = path[seen_local[p]:]
                    res = (len(cyc), min(pt[0] for pt in cyc))
                    break
                seen_local[p] = len(path)
                path.append(p)
                a, b, _ = step(a, b, c=1)
            for pt in path:
                memo_basin[pt] = res
            basin_counts[res] += 1
    e.check('census501_basins_subset', set(basin_counts.keys()) == {(1, 1), (2, 1)})
    total_pairs_501 = sum(basin_counts.values())
    e.check('census501_total', total_pairs_501 == 63001)
    e.emit('census501_bound', census_bound, note='input_param:odd_pair_census_ceiling')
    e.emit('census501_pairs', total_pairs_501)
    e.emit('census501_to_11', basin_counts[(1, 1)])
    e.emit('census501_to_13', basin_counts[(2, 1)])

    # 2. Smallest 12-cycle, linear closure, 322-term independent-set sum, reversal twin
    k12 = [1, 2, 2, 1, 1, 1, 2, 2, 2, 1, 4, 1]
    a12_sol, b12_sol, det12 = solve_cycle_eq(k12, c=1)
    e.check('c12_solve', a12_sol == 768247 and b12_sol == 3121313 and det12 == Fraction(1, 1 << 20))
    S12, tr12, D12, _Q12 = trace_and_d(k12)
    e.check('c12_trace_d', S12 == 20 and tr12 == 1048576 and D12 == 1 and is_primitive(k12))
    c12_a_int, c12_b_int = int(a12_sol), int(b12_sol)
    terms12, got12 = walk(c12_a_int, c12_b_int, len(k12), c=1)
    expected_terms12 = [
        768247, 3121313, 3505437, 2533047, 2142883, 3409407,
        4480849, 6185553, 4212989, 3652883, 2879689, 4706131,
    ]
    e.check('c12_walk', got12 == k12 and terms12[:-2] == expected_terms12 and terms12[-2:] == [c12_a_int, c12_b_int])
    e.emit('c12_a', c12_a_int)
    e.emit('c12_b', c12_b_int)
    e.emit('c12_max', max(terms12[:-2]))
    e.emit('c12_min_bits', min(x.bit_length() for x in terms12[:-2]))
    e.emit('c12_max_bits', max(x.bit_length() for x in terms12[:-2]))
    e.emit('c12_tr', tr12)

    # Exact linear closure equations derived directly by integer propagation
    (lin_a1, lin_b1, lin_c1, lin_e1), (lin_a2, lin_b2, lin_c2, lin_e2) = propagate_linear_closure(k12, c=1)
    lin_ma1 = (1 << lin_e1) - lin_a1
    lin_mb2 = (1 << lin_e2) - lin_b2
    lin_det = lin_ma1 * lin_mb2 - lin_b1 * lin_a2
    e.check('c12_lin_exps', lin_e1 == 19 and lin_e2 == 20)
    e.check('c12_lin1', lin_a1 * c12_a_int + lin_b1 * c12_b_int + lin_c1 == (1 << lin_e1) * c12_a_int)
    e.check('c12_lin2', lin_a2 * c12_a_int + lin_b2 * c12_b_int + lin_c2 == (1 << lin_e2) * c12_b_int)
    e.check('c12_det', lin_det == (1 << 19))
    e.emit('c12_lin_a1', lin_a1)
    e.emit('c12_lin_b1', lin_b1)
    e.emit('c12_lin_c1', lin_c1)
    e.emit('c12_lin_a2', lin_a2)
    e.emit('c12_lin_b2', lin_b2)
    e.emit('c12_lin_c2', lin_c2)
    e.emit('c12_lin_ma1', lin_ma1)
    e.emit('c12_lin_mb2', lin_mb2)
    e.emit('c12_lin_det', lin_det)

    # Reversal twin
    k12_rev = list(reversed(k12))
    ok_rev, terms_rev = verify_cycle_pattern(k12_rev, c=1)
    e.check('c12_rev_ok', ok_rev)
    canon_rev = list(canonical_rotation(k12_rev, terms_rev))
    e.check('c12_rev_pat', canon_rev == [2, 2, 2, 1, 1, 1, 2, 2, 1, 1, 4, 1])
    a_rev, b_rev, _ = solve_cycle_eq(canon_rev, c=1)
    e.check('c12_rev_pair', (int(a_rev), int(b_rev)) == (1102001, 4297121))
    e.emit('c12_rev_a', int(a_rev))
    e.emit('c12_rev_b', int(b_rev))

    # 322-term independent-set decomposition
    n_sets, isum12, exps12 = indep_set_sum(k12)
    e.check('c12_isets', n_sets == lucas(12) == 322 and isum12 == (1 << 20))
    e.check('c12_hist', dict(sorted(exps12.items())) == {8: 6, 9: 47, 10: 97, 11: 71, 12: 42, 13: 44, 14: 15})
    for exp_k in range(8, 15):
        e.emit(f'hist_e{exp_k}', exps12[exp_k])

    # 200 deterministic random checks of Theorem 1(1)
    rng = random.Random(20261124)
    checked_rand = 0
    for L in range(2, 13):
        for _ in range(18 if L < 12 else 20):
            ks = [rng.randint(1, 5) for _ in range(L)]
            S, tr, D, _ = trace_and_d(ks)
            cnt, isum, _ = indep_set_sum(ks)
            e.check(f'rand_thm1_{checked_rand}', cnt == lucas(L) and isum == tr and tr % (1 << ((L + 1) // 2)) == 0)
            _, tr_rev, _, _ = trace_and_d(list(reversed(ks)))
            e.check(f'rand_rev_{checked_rand}', tr_rev == tr)
            checked_rand += 1
    e.emit('rand_checks', checked_rand)

    # 3. Complete unimodular DFS up to S <= L + L_L - 1 for even L <= 12 (matching Lean's newMax pruning)
    dfs_nodes = {}
    for L in [2, 4, 6, 8, 10, 12]:
        cap = L + lucas(L) - 1
        pats, nodes = exhaustive_unimodular_dfs_lastmax(L, cap)
        dfs_nodes[L] = nodes
        raw_canon = []
        for p in pats:
            e.check(f'dfs_L{L}_raw_primitive', is_primitive(p))
            ok_p, t_p = verify_cycle_pattern(p, c=1)
            e.check(f'dfs_L{L}_hit_ok', ok_p)
            raw_canon.append(canonical_rotation(p, t_p))
        if L <= 10:
            e.check(f'dfs_L{L}_zero', len(pats) == 0)
        else:
            e.check(
                'dfs_L12_exact2',
                len(pats) == 2 and set(raw_canon) == {
                    (1, 2, 2, 1, 1, 1, 2, 2, 2, 1, 4, 1),
                    (2, 2, 2, 1, 1, 1, 2, 2, 1, 1, 4, 1),
                },
            )
    e.emit('dfs_nodes_L12', dfs_nodes[12])

    # 4. All 334 archived loops in data/patterns.txt (1 small L=2 + 333 unimodular L=12..36)
    by_L = defaultdict(list)
    seen_canon = set()
    total_lines = 0
    for line in PATTERNS_PATH.read_text(encoding='utf-8').splitlines():
        if not line.strip() or line.startswith('#'):
            continue
        total_lines += 1
        L_s, S_s, ks_s, pair_s, _src = line.split()
        L = int(L_s)
        S_file = int(S_s)
        ks = [int(x) for x in ks_s.split(',')]
        pa, pb = (int(x) for x in pair_s.split(','))
        S, _tr, D, _ = trace_and_d(ks)
        ok, terms = verify_cycle_pattern(ks, c=1)
        crot = canonical_rotation(ks, terms) if ok else None
        e.check(
            f'loop_row_{total_lines}',
            len(ks) == L
            and sum(ks) == S_file
            and S == S_file
            and is_primitive(ks)
            and (1 << S) > 3**L
            and ok
            and (terms[0], terms[1]) == (pa, pb)
            and terms[0] == min(terms)
            and crot not in seen_canon,
        )
        seen_canon.add(crot)
        by_L[L].append((S, ks, terms, D))

    e.check('total_archived_rows', total_lines == 334)
    loops_12_36 = sum(len(by_L[L]) for L in range(12, 37, 2))
    e.check('total_unimodular_333', loops_12_36 == 333)
    e.check('all_333_D1', all(D == 1 for L in range(12, 37, 2) for _, _, _, D in by_L[L]))
    e.emit('total_archived', total_lines)
    e.emit('total_unimodular', loops_12_36)

    # Reversal closure across all 308 loops at L = 12..22
    count_12_22 = 0
    for L in [12, 14, 16, 18, 20, 22]:
        canon_set = {canonical_rotation(ks, terms) for _, ks, terms, _ in by_L[L]}
        for idx, (_, ks, _, _) in enumerate(by_L[L]):
            rev = list(reversed(ks))
            ok_r, terms_r = verify_cycle_pattern(rev, c=1)
            e.check(f'rev_L{L}_{idx}', ok_r and canonical_rotation(rev, terms_r) in canon_set)
            count_12_22 += 1
    e.check('rev_308_count', count_12_22 == 308)
    e.emit('loops_12_22', count_12_22)

    # Headline L = 36 witness
    s36, _ks36, terms36, d36 = by_L[36][0]
    e.check('headline_36', s36 == 59 and d36 == 1 and terms36[0] == 1460685166063904419 and terms36[1] == 2328020849736368435)
    e.emit('c36_a', terms36[0])
    e.emit('c36_b', terms36[1])
    e.emit('c36_S', s36)
    e.emit('c36_a_sci', terms36[0], tex=format_tex_sci2(terms36[0]))

    # Emit Table 1 (census_rows): Col 4 = Lean-proved status & proved unimodular cap ONLY; Col 5 = historical external C/GMP caps
    cgmp_meta = {
        2: ('Small loop (Lean)', '600 (no other prim.)'),
        4: ('0 uni. (Lean, $S\\le 10$)', '600'),
        6: ('0 uni. (Lean, $S\\le 23$)', '600'),
        8: ('0 uni. (Lean, $S\\le 54$)', '400'),
        10: ('0 uni. (Lean, $S\\le 132$)', '300'),
        12: ('Complete uni. (Lean, $S\\le 333$)', '160'),
        14: ('Verified (Lean)', '90 (uni. 42, exact)'),
        16: ('Verified (Lean)', '66 (uni. 40, exact)'),
        18: ('Verified (Lean)', '40 (exact)'),
        20: ('Verified (Lean)', '40 (exact)'),
        22: ('Verified (Lean)', '42 (exact)'),
        24: ('Verified (Lean)', 'targeted'),
        26: ('Verified (Lean)', 'targeted'),
        28: ('Verified (Lean)', 'targeted'),
        30: ('Verified (Lean)', 'targeted'),
        32: ('Verified (Lean)', 'targeted'),
        34: ('Verified (Lean)', 'targeted'),
        36: ('Verified (Lean)', 'targeted'),
    }
    table_rows = []
    for L in range(2, 37, 2):
        LL = lucas(L)
        rows = by_L.get(L, [])
        cnt = len(rows)
        status_str, smax_str = cgmp_meta[L]
        if cnt == 0:
            s_rng = '---'
            min_str = '---'
            d_str = '---'
        else:
            s_vals = sorted({r[0] for r in rows})
            s_rng = f'${s_vals[0]}$' if len(s_vals) == 1 else f'${s_vals[0]}$--${s_vals[-1]}$'
            min_str = f'${format_tex_int(min(r[2][0] for r in rows))}$'
            d_vals = sorted({r[3] for r in rows})
            d_str = '$\\{' + ', '.join(str(d) for d in d_vals) + '\\}$'
        table_rows.append(
            f'{L} & ${format_tex_int(LL)}$ & {cnt} & {status_str} & {smax_str} & {s_rng} & {min_str} & {d_str}'
        )
    e.emit_table('census_rows', ' \\\\\n'.join(table_rows) + ' \\\\')

    # 5. Mirror map T_{-1} infinite 5-cycle family (20 values K = 11..201)
    mirror_cnt = 0
    for K in range(11, 202, 10):
        e.check(f'mirror_div_{K}', ((1 << (K + 1)) + 7) % 11 == 0)
        x = ((1 << (K + 1)) + 7) // 11
        ks_m = [1, 1, 1, 1, K]
        _S, _tr, D_m, _ = trace_and_d(ks_m)
        t_m, g_m = walk(2 * x - 1, 1, 5, c=-1)
        e.check(
            f'mirror_walk_{K}',
            x % 8 == 5 and D_m == -121 and g_m == ks_m
            and t_m == [2 * x - 1, 1, x, x, (3 * x - 1) // 2, 2 * x - 1, 1],
        )
        mirror_cnt += 1
    e.emit('mirror_checked', mirror_cnt)

    # 6. Negative-mutation controls & Section 1 Python box
    plus1_total = len(k12)
    plus1_broken = 0
    for i in range(plus1_total):
        mut = list(k12)
        mut[i] += 1
        _Su, _tru, Du, _ = trace_and_d(mut)
        ok_u, _ = verify_cycle_pattern(mut, c=1)
        e.check(f'mut_plus1_{i}', Du != 1 and not ok_u)
        plus1_broken += 1
    minus1_total = 0
    minus1_broken = 0
    for i in range(len(k12)):
        if k12[i] > 1:
            minus1_total += 1
            mut = list(k12)
            mut[i] -= 1
            _Su, _tru, Du, _ = trace_and_d(mut)
            ok_u, _ = verify_cycle_pattern(mut, c=1)
            e.check(f'mut_minus1_{i}', Du != 1 and not ok_u)
            minus1_broken += 1
    mut_all_total = plus1_total + minus1_total
    mut_all_broken = plus1_broken + minus1_broken
    e.check('mut_totals', plus1_broken == 12 and minus1_broken == 6)
    e.emit_ratio('mut_plus1_ratio', plus1_broken, plus1_total, sep='/')
    e.emit_ratio('mut_minus1_ratio', minus1_broken, minus1_total, sep='/')
    e.emit_ratio('mut_total_ratio', mut_all_broken, mut_all_total, sep='/')

    nb_expected = {
        (-2, 0): ({1}, 63),
        (2, 0): ({1, 3}, 225),
        (0, -2): ({1, 3}, 165),
        (0, 2): ({1}, 151),
    }
    nb_steps = {}
    for (da, db), (exp_orb, exp_pre) in nb_expected.items():
        cyc, pre = loop_from(c12_a_int + da, c12_b_int + db, c=1)
        e.check(f'nb_{da}_{db}', set(cyc) == exp_orb and pre == exp_pre)
        nb_steps[(da, db)] = pre
    e.check('nb_minus2_63', nb_steps[(-2, 0)] == 63)
    e.check('nb_max_225', max(nb_steps.values()) == 225)
    e.emit('nb_minus2_term', nb_steps[(-2, 0)])
    e.emit('nb_max_steps', max(nb_steps.values()))
    e.emit_ratio('nb_collapse_ratio', len(nb_steps), len(nb_expected), sep='/')

    # Verbatim Box 1 check (must match Section 1 pythonbox verbatim)
    a, b = 768247, 3121313
    ks = []
    for _ in range(12):
        m = 2 * b + a + 1
        k = (m & -m).bit_length() - 1
        a, b = b, m >> k
        ks.append(k)
    assert (a, b) == (768247, 3121313) and sum(ks) == 20
    e.check('box1_exact', (a, b) == (c12_a_int, c12_b_int) and sum(ks) == 20 and ks == k12)

    e.save()
    print(f"Section 1: {checked_rand} random trace checks (L=2..12), 0 mismatches; {total_pairs_501}-pair census ({basin_counts[(1, 1)]} to (1,1), {basin_counts[(2, 1)]} to (1,3))")
    print(f"Section 2: 4 small loops verified; L=12 witness ({c12_a_int}, {c12_b_int}) S={S12} tr={tr12} D={D12} + twin ({int(a_rev)}, {int(b_rev)})")
    print(f"Section 3: complete unimodular DFS L=2..10 (0 found) and L=12 (2 orbits, {dfs_nodes[12]} nodes); 322 independent sets sum to 2^20")
    print(f"Section 4: all {loops_12_36} unimodular loops (L=12..36) + {mirror_cnt} mirror 5-cycles + 18/18 exponent mutations + 4/4 neighbor collapses + Box 1")
    print("ALL CHECKS PASSED")


if __name__ == '__main__':
    main()
