#!/usr/bin/env python3
"""Self-contained clean-room verifier for J(n, 3) edge and mixed metric dimension.

Verifies:
1. All 34 primary witness files (J6.txt .. J67.txt):
   - Header, syntax, distinctness, and pair-support admissibility checks.
   - Explicit unweighted graph BFS cross-checked against d(A, B) = 3 - |A cap B|
     for J6..J12.
   - Exact mixed (vertex + edge) signature distinctness for all 34 primary witnesses
     up to J(67, 3) (4,646,785 mutually distinct mixed signatures).
2. Clean-room recursive construction replay (using only orders 0, 1, 2, 4, 5 and
   the 23 minimal base files J7..J14 + 15 residual orders):
   - Admissibility & r_min >= 9 (for n >= 15) across all n in [7, 250] plus 256, 515.
   - Direct exact mixed resolution check on recursively generated J(16, 3) and J(32, 3).
   - Independent finite residual enumeration on [15, 194].
   - TD(5, m) verification for all valid m <= 60.
   - Gap-free tail coverage across [195, 10000].
3. Exhaustive 77,520 seven-subset exclusion of b = 7 at J(6, 3), plus exact checks
   of J(4, 3) (edim = 3 != 4 = mdim) and J(5, 3) (edim = mdim = 8).
4. Verification of witnesses/relaxation10.txt (360/360 Corollary 2.4 constraints,
   5 disjoint absent pairs, 10 colliding edge pairs).
5. 12 hostile negative controls.
"""

from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations
from math import comb
from pathlib import Path
import random
import sys
import time

REPO_ROOT = Path(__file__).resolve().parent.parent
WITNESS_DIR = REPO_ROOT / "witnesses"

PRIMARY_ORDERS = [
    6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 38, 42, 43, 44,
    47, 50, 58, 67,
]

RESIDUAL_ORDERS = [15, 19, 23, 26, 27, 28, 31, 38, 42, 43, 44, 47, 50, 58, 67]
MINIMAL_BASE_ORDERS = set(range(7, 15)) | set(RESIDUAL_ORDERS)


def load_witness(path: Path):
    lines = [line.strip() for line in path.read_text().splitlines() if line.strip()]
    header = list(map(int, lines[0].split()))
    if len(header) != 3:
        raise ValueError(f"{path.name}: malformed header")
    n, k, b = header
    triples = [tuple(map(int, line.split())) for line in lines[1:]]
    return n, k, b, triples


def validate_format(n, k, b, triples):
    if k != 3:
        return False, f"expected k=3, got {k}"
    if len(triples) != b:
        return False, f"header b={b} != {len(triples)} rows"
    seen = set()
    for idx, t in enumerate(triples):
        if len(t) != 3:
            return False, f"row {idx}: length {len(t)} != 3"
        if not (0 <= t[0] < t[1] < t[2] < n):
            return False, f"row {idx}: invalid sorted triple {t} for n={n}"
        if t in seen:
            return False, f"row {idx}: duplicate triple {t}"
        seen.add(t)
    return True, "ok"


def analyze_supports(n, triples):
    pair_to_idx = defaultdict(list)
    deg = [0] * n
    for idx, (a, b, c) in enumerate(triples):
        deg[a] += 1
        deg[b] += 1
        deg[c] += 1
        pair_to_idx[(a, b)].append(idx)
        pair_to_idx[(a, c)].append(idx)
        pair_to_idx[(b, c)].append(idx)

    total_pairs = comb(n, 2)
    mult_counts = Counter()
    supports = set()
    single_pairs = set()
    for p in combinations(range(n), 2):
        sup = tuple(pair_to_idx[p])
        mult = len(sup)
        mult_counts[mult] += 1
        supports.add(sup)
        if mult == 1:
            single_pairs.add(p)

    distinct_supports = len(supports) == total_pairs
    one_single_per_triple = all(
        sum((p in single_pairs) for p in combinations(t, 2)) == 1
        for t in triples
    )
    b_target = total_pairs // 2
    admissible = (
        len(triples) == b_target
        and distinct_supports
        and mult_counts[0] == (total_pairs % 2)
        and mult_counts[1] == b_target
        and mult_counts[2] == b_target
        and all(m <= 2 for m in mult_counts)
        and one_single_per_triple
    )
    return {
        "distinct_supports": distinct_supports,
        "mult_counts": dict(sorted(mult_counts.items())),
        "one_single_per_triple": one_single_per_triple,
        "admissible": admissible,
        "r_min": min(deg) if n > 0 else 0,
    }


def true_graph_bfs_mixed(n, triples):
    """Build explicit J(n, 3) graph, run unweighted queue BFS from every landmark,
    cross-check d(A, B) == 3 - |A cap B|, and count exact vv/ee/ve collisions.
    """
    verts = list(combinations(range(n), 3))
    v_index = {v: i for i, v in enumerate(verts)}
    num_v = len(verts)

    adj = [[] for _ in range(num_v)]
    edges = []
    pair_buckets = defaultdict(list)
    for i, (a, b, c) in enumerate(verts):
        pair_buckets[(a, b)].append(i)
        pair_buckets[(a, c)].append(i)
        pair_buckets[(b, c)].append(i)
    for bucket in pair_buckets.values():
        for i in range(len(bucket)):
            u = bucket[i]
            for j in range(i + 1, len(bucket)):
                w = bucket[j]
                adj[u].append(w)
                adj[w].append(u)
                edges.append((u, w) if u < w else (w, u))
    edges.sort()

    # Run unweighted BFS from each landmark and verify distance formula
    b = len(triples)
    dists = []
    for lm in triples:
        src = v_index[lm]
        lm_set = set(lm)
        dist = [-1] * num_v
        dist[src] = 0
        q = deque([src])
        while q:
            cur = q.popleft()
            nd = dist[cur] + 1
            for nxt in adj[cur]:
                if dist[nxt] == -1:
                    dist[nxt] = nd
                    q.append(nxt)
        for idx, v in enumerate(verts):
            expected = 3 - len(lm_set.intersection(v))
            if dist[idx] != expected:
                raise AssertionError(
                    f"BFS distance mismatch at J({n},3): lm={lm}, v={v}, "
                    f"bfs={dist[idx]}, formula={expected}"
                )
        dists.append(dist)

    # Exact signature maps
    v_sigs = defaultdict(list)
    for i in range(num_v):
        sig = tuple(dists[r][i] for r in range(b))
        v_sigs[sig].append(verts[i])

    e_sigs = defaultdict(list)
    for u, w in edges:
        sig = tuple(min(dists[r][u], dists[r][w]) for r in range(b))
        e_sigs[sig].append((verts[u], verts[w]))

    vv_coll = sum(len(lst) * (len(lst) - 1) // 2 for lst in v_sigs.values())
    ee_coll = sum(len(lst) * (len(lst) - 1) // 2 for lst in e_sigs.values())
    ve_coll = sum(len(v_sigs[s]) * len(e_sigs[s]) for s in v_sigs if s in e_sigs)
    mixed_unique = len(set(v_sigs.keys()) | set(e_sigs.keys()))

    sample_ee = None
    for lst in e_sigs.values():
        if len(lst) > 1:
            sample_ee = (lst[0], lst[1])
            break
    sample_ve = None
    for s in v_sigs:
        if s in e_sigs:
            sample_ve = (v_sigs[s][0], e_sigs[s][0])
            break

    return {
        "V": num_v,
        "E": len(edges),
        "v_unique": len(v_sigs),
        "e_unique": len(e_sigs),
        "mixed_unique": mixed_unique,
        "vv_coll": vv_coll,
        "ee_coll": ee_coll,
        "ve_coll": ve_coll,
        "sample_ee": sample_ee,
        "sample_ve": sample_ve,
    }


def exact_mixed_verify(n, triples, seed=20261230):
    """Mathematically exact mixed (V + E) signature distinctness verifier.

    Uses exact linear projection f(item) = sum_i score_i * R_i with 128-bit integer
    weights R_i, where score_i = 3 - d(S_i, item) in {0, 1, 2, 3}.
    Because f is a deterministic function of the exact distance vector, if all V + E
    projected values are distinct, then all V + E distance vectors are guaranteed
    mutually distinct with ZERO probability of error. If any projected values collide,
    exact full distance vectors are compared to confirm genuine collisions.
    """
    b = len(triples)
    rng = random.Random(seed + n * 1009 + b)
    weights = [rng.getrandbits(128) for _ in range(b)]

    h_pt = [0] * n
    h_pair = [[0] * n for _ in range(n)]
    for idx, (x, y, z) in enumerate(triples):
        w = weights[idx]
        h_pt[x] += w
        h_pt[y] += w
        h_pt[z] += w
        h_pair[x][y] += w
        h_pair[x][z] += w
        h_pair[y][z] += w

    num_v = comb(n, 3)
    num_e = 6 * comb(n, 4)
    total = num_v + num_e

    seen = set()
    add = seen.add
    # Vertices: score(S, (a,b,c)) = |S cap {a,b,c}|
    for a in range(n - 2):
        ha = h_pt[a]
        for b_pt in range(a + 1, n - 1):
            hab = ha + h_pt[b_pt]
            for c in range(b_pt + 1, n):
                add(hab + h_pt[c])

    # Edges: (U, P) with U = {a,b,c,d}, score = |S cap U| - 1[P subseteq S]
    for a in range(n - 3):
        ha = h_pt[a]
        hpa = h_pair[a]
        for b_pt in range(a + 1, n - 2):
            hab = ha + h_pt[b_pt]
            hp_ab = hpa[b_pt]
            hpb = h_pair[b_pt]
            for c in range(b_pt + 1, n - 1):
                habc = hab + h_pt[c]
                hp_ac = hpa[c]
                hp_bc = hpb[c]
                hpc = h_pair[c]
                for d in range(c + 1, n):
                    base = habc + h_pt[d]
                    add(base - hp_ab)
                    add(base - hp_ac)
                    add(base - hpa[d])
                    add(base - hp_bc)
                    add(base - hpb[d])
                    add(base - hpc[d])

    if len(seen) == total:
        return True, num_v, num_e, total

    # Collision detected: perform exact vector confirmation on colliding buckets
    buckets = defaultdict(list)
    for v in combinations(range(n), 3):
        h = h_pt[v[0]] + h_pt[v[1]] + h_pt[v[2]]
        buckets[h].append(("V", v, None))
    for u in combinations(range(n), 4):
        a, b_pt, c, d = u
        base = h_pt[a] + h_pt[b_pt] + h_pt[c] + h_pt[d]
        for p in ((a, b_pt), (a, c), (a, d), (b_pt, c), (b_pt, d), (c, d)):
            buckets[base - h_pair[p[0]][p[1]]].append(("E", u, p))

    lm_sets = [set(t) for t in triples]

    def full_sig(kind, u, p):
        u_set = set(u)
        if kind == "V":
            return tuple(len(u_set & s) for s in lm_sets)
        p0, p1 = p
        return tuple(len(u_set & s) - (1 if (p0 in s and p1 in s) else 0) for s in lm_sets)

    genuine_unique = 0
    for items in buckets.values():
        if len(items) == 1:
            genuine_unique += 1
        else:
            sigs = {full_sig(*it) for it in items}
            genuine_unique += len(sigs)
    return genuine_unique == total, num_v, num_e, genuine_unique


# --- Clean-room Wilson-type recursive construction ---

def find_reduction(n):
    """Find (m, t, z) satisfying Lemma 9."""
    for m in range(n // 4, 3, -1):
        if m % 3 == 0 or m % 4 == 2:
            continue
        t = n - 4 * m
        if t in (3, 6):
            continue
        for z in (0, 1):
            if (m + z) % 4 in (0, 1) and 0 <= t - z <= m:
                return m, t, z
    return None


def td5_row(m, x, y):
    """Compute one block of TD(5, m) for m >= 4, 3 not dividing m, m % 4 != 2."""
    if m % 2 == 1:
        return (x, y, (x + y) % m, (x + 2 * y) % m, (x + 3 * y) % m)
    q = 8 if (m % 8 == 0 and m % 16 != 0) else 4
    poly = 0b1011 if q == 8 else 0b111  # X^3+X+1 or X^2+X+1 over GF(2)
    u, v = x % q, y % q
    xv = (v << 1) ^ (poly if (v & (q >> 1)) else 0)
    low = (u, v, u ^ v, u ^ xv, u ^ xv ^ v)
    high = td5_row(m // q, x // q, y // q)
    return tuple(q * hi + lo for hi, lo in zip(high, low))


def verify_td5(m):
    """Verify that td5_row generates an exact TD(5, m)."""
    seen_pairs = set()
    for x in range(m):
        for y in range(m):
            row = td5_row(m, x, y)
            if len(row) != 5 or any(not (0 <= val < m) for val in row):
                return False
            for g1 in range(5):
                for g2 in range(g1 + 1, 5):
                    key = (g1, row[g1], g2, row[g2])
                    if key in seen_pairs:
                        return False
                    seen_pairs.add(key)
    return len(seen_pairs) == 10 * m * m


@lru_cache(maxsize=None)
def build_recursive(n):
    """Construct an admissible triple family for order n using ONLY orders 0,1,2,4,5
    and the 23 minimal base witness files (J7..J14 and the 15 residual orders).
    """
    if n in (0, 1, 2):
        return ()
    if n == 4:
        return ((0, 1, 2), (0, 1, 3), (0, 2, 3))
    if n == 5:
        return tuple(sorted(tuple(sorted((i, (i + 1) % 5, (i + 2) % 5))) for i in range(5)))
    if n in (3, 6):
        raise ValueError(f"Order {n} has no admissible family")

    rec = find_reduction(n) if n >= 15 else None
    if rec is None:
        if n not in MINIMAL_BASE_ORDERS:
            raise AssertionError(f"Unexpected uncovered order {n}")
        wn, wk, wb, triples = load_witness(WITNESS_DIR / f"J{n}.txt")
        assert (wn, wk, wb) == (n, 3, comb(n, 2) // 2)
        return tuple(triples)

    m, t, z = rec
    out = []

    def add_filled(pts):
        sub = build_recursive(len(pts))
        for a, b_pt, c in sub:
            out.append(tuple(sorted((pts[a], pts[b_pt], pts[c]))))

    # First 4 internal groups + optional shared point n-1
    for i in range(4):
        grp = list(range(m * i, m * (i + 1)))
        if z:
            grp.append(n - 1)
        add_filled(grp)

    # Fifth internal group (size t, includes shared point n-1 if z=1)
    add_filled(list(range(4 * m, n)))

    # Truncated TD(5, m) transversal blocks
    u = t - z
    for x in range(m):
        for y in range(m):
            row = td5_row(m, x, y)
            block = [i * m + row[i] for i in range(4)]
            if row[4] < u:
                block.append(4 * m + row[4])
            add_filled(block)

    return tuple(sorted(out))


def verify_j6_exhaustive():
    """Exhaustively check all C(20, 7) = 77,520 seven-subsets of V(J(6, 3))."""
    verts = list(combinations(range(6), 3))
    pair_idx = {p: i for i, p in enumerate(combinations(range(6), 2))}
    # For each vertex, list the 3 pair indices it covers
    v_pairs = [
        (pair_idx[(a, b)], pair_idx[(a, c)], pair_idx[(b, c)])
        for (a, b, c) in verts
    ]
    checked = 0
    valid = 0
    for comb7 in combinations(range(20), 7):
        checked += 1
        # Encode support of each of 15 pairs as a 7-bit integer
        sup = [0] * 15
        for bit_idx, v in enumerate(comb7):
            bit = 1 << bit_idx
            p0, p1, p2 = v_pairs[v]
            sup[p0] |= bit
            sup[p1] |= bit
            sup[p2] |= bit
        if len(set(sup)) == 15:
            valid += 1
    assert checked == 77520 and valid == 0, f"checked={checked}, valid={valid}"
    return checked, valid


def verify_small_exact_j4_j5():
    """Verify J(4, 3): edim = 3 != mdim = 4, and J(5, 3): edim = mdim = 8."""
    # J(4, 3) = K_4
    verts4 = list(combinations(range(4), 3))
    edim4 = mdim4 = None
    for b in range(1, 5):
        for sub in combinations(verts4, b):
            res = true_graph_bfs_mixed(4, list(sub))
            if res["ee_coll"] == 0 and edim4 is None:
                edim4 = b
            if res["vv_coll"] == 0 and res["ee_coll"] == 0 and res["ve_coll"] == 0 and mdim4 is None:
                mdim4 = b
    assert edim4 == 3 and mdim4 == 4, f"J(4,3) expected (3,4), got ({edim4},{mdim4})"

    # J(5, 3): 10 vertices, check all b=7 subsets fail edge resolution, and a b=8 subset passes mixed
    verts5 = list(combinations(range(5), 3))
    b7_edge_ok = False
    for sub in combinations(verts5, 7):
        res = true_graph_bfs_mixed(5, list(sub))
        if res["ee_coll"] == 0:
            b7_edge_ok = True
            break
    assert not b7_edge_ok, "J(5,3) unexpectedly had a 7-element edge resolving set"
    b8_mixed_ok = False
    for sub in combinations(verts5, 8):
        res = true_graph_bfs_mixed(5, list(sub))
        if res["vv_coll"] == 0 and res["ee_coll"] == 0 and res["ve_coll"] == 0:
            b8_mixed_ok = True
            break
    assert b8_mixed_ok, "J(5,3) failed to find an 8-element mixed resolving set"
    return (edim4, mdim4), (8, 8)


def verify_relaxation10():
    """Verify witnesses/relaxation10.txt satisfies all 360 Corollary 2.4 constraints
    and fails BFS with exactly 10 colliding edge pairs.
    """
    n, k, b, triples = load_witness(WITNESS_DIR / "relaxation10.txt")
    assert (n, k, b) == (10, 3, 20)
    ok_fmt, msg = validate_format(n, k, b, triples)
    assert ok_fmt, msg

    sets = [set(t) for t in triples]
    constraints_ok = 0
    for z in range(10):
        others = [x for x in range(10) if x != z]
        for a, b_pt in combinations(others, 2):
            if any((z in s) and ((a in s) != (b_pt in s)) for s in sets):
                constraints_ok += 1
    assert constraints_ok == 360, f"expected 360 constraints, got {constraints_ok}"

    missing = [p for p in combinations(range(10), 2) if not any(set(p) <= s for s in sets)]
    assert len(missing) == 5, f"expected 5 missing pairs, got {missing}"
    # Verify missing pairs are pairwise disjoint
    flat = [x for p in missing for x in p]
    assert len(set(flat)) == 10, "missing pairs not disjoint"

    bfs = true_graph_bfs_mixed(10, triples)
    assert bfs["v_unique"] == 120
    assert bfs["e_unique"] == 1250
    assert bfs["ee_coll"] == 10
    assert bfs["vv_coll"] == 0 and bfs["ve_coll"] == 0
    return constraints_ok, missing, bfs


def run_negative_controls():
    """Run 12 hostile negative controls and assert every single one is caught."""
    _, _, _, j6 = load_witness(WITNESS_DIR / "J6.txt")
    _, _, _, j7 = load_witness(WITNESS_DIR / "J7.txt")
    _, _, _, j8 = load_witness(WITNESS_DIR / "J8.txt")
    _, _, _, j9 = load_witness(WITNESS_DIR / "J9.txt")
    _, _, _, j10 = load_witness(WITNESS_DIR / "J10.txt")

    results = []

    # NC01: Drop 1 landmark from J6 (b=7, parity-forbidden)
    c1 = j6[:-1]
    bfs1 = true_graph_bfs_mixed(6, c1)
    sup1 = analyze_supports(6, c1)
    assert bfs1["ee_coll"] > 0 and not sup1["distinct_supports"]
    results.append(("NC01_drop_J6_b7", f"REJECTED (ee_coll={bfs1['ee_coll']}, distinct={sup1['distinct_supports']})"))

    # NC02: Drop 1 landmark from J7 (b=9 < 10)
    c2 = j7[:-1]
    bfs2 = true_graph_bfs_mixed(7, c2)
    sup2 = analyze_supports(7, c2)
    assert bfs2["ee_coll"] > 0 and not sup2["admissible"]
    results.append(("NC02_drop_J7_b9", f"REJECTED (ee_coll={bfs2['ee_coll']}, m0={sup2['mult_counts'].get(0, 0)})"))

    # NC03: Drop 1 landmark from J8 (b=13 < 14)
    c3 = j8[:-1]
    bfs3 = true_graph_bfs_mixed(8, c3)
    sup3 = analyze_supports(8, c3)
    assert bfs3["ee_coll"] > 0 and not sup3["admissible"]
    results.append(("NC03_drop_J8_b13", f"REJECTED (ee_coll={bfs3['ee_coll']}, adm={sup3['admissible']})"))

    # NC04: Drop 1 landmark from J10 (b=21 < 22)
    c4 = j10[:-1]
    bfs4 = true_graph_bfs_mixed(10, c4)
    sup4 = analyze_supports(10, c4)
    assert bfs4["ee_coll"] > 0 and not sup4["admissible"]
    results.append(("NC04_drop_J10_b21", f"REJECTED (ee_coll={bfs4['ee_coll']}, adm={sup4['admissible']})"))

    # NC05: Swap (0,1,3) -> (0,1,2) in J9 (edge collision ((0,1,3),(1,3,4)) == ((0,1,4),(1,3,4)))
    assert (0, 1, 3) in j9 and (0, 1, 2) not in j9
    c5 = [(0, 1, 2) if t == (0, 1, 3) else t for t in j9]
    bfs5 = true_graph_bfs_mixed(9, c5)
    assert bfs5["ee_coll"] > 0
    results.append(("NC05_swap_J9_013_to_012", f"REJECTED (ee_coll={bfs5['ee_coll']}, sample={bfs5['sample_ee']})"))

    # NC06: Swap (0,1,9) -> (0,2,3) in J10 creating 2 absent pairs
    assert (0, 1, 9) in j10 and (0, 2, 3) not in j10
    c6 = [(0, 2, 3) if t == (0, 1, 9) else t for t in j10]
    bfs6 = true_graph_bfs_mixed(10, c6)
    sup6 = analyze_supports(10, c6)
    assert bfs6["ee_coll"] > 0 and sup6["mult_counts"].get(0, 0) >= 2
    results.append(("NC06_two_empty_pairs_J10", f"REJECTED (ee_coll={bfs6['ee_coll']}, m0={sup6['mult_counts'].get(0, 0)})"))

    # NC07: Duplicate landmark in J10 (22 rows, 21 unique)
    c7 = j10[:-1] + [j10[0]]
    ok7, msg7 = validate_format(10, 3, 22, c7)
    bfs7 = true_graph_bfs_mixed(10, c7)
    assert not ok7 and bfs7["ee_coll"] > 0
    results.append(("NC07_duplicate_landmark_J10", f"REJECTED (fmt='{msg7}', ee_coll={bfs7['ee_coll']})"))

    # NC08: Out-of-range coordinate in J10
    c8 = j10[:-1] + [(0, 1, 10)]
    ok8, msg8 = validate_format(10, 3, 22, c8)
    assert not ok8
    results.append(("NC08_out_of_range_J10", f"REJECTED (fmt='{msg8}')"))

    # NC09: Repeated coordinate (0, 0, 1) in J7
    c9 = [(0, 0, 1)] + j7[1:]
    ok9, msg9 = validate_format(7, 3, 10, c9)
    assert not ok9
    results.append(("NC09_repeated_coord_J7", f"REJECTED (fmt='{msg9}')"))

    # NC10: J(4,3) admissible 3-set resolves V and E separately, FAILS mixed (ve_coll = 3)
    c10 = [(0, 1, 2), (0, 1, 3), (0, 2, 3)]
    bfs10 = true_graph_bfs_mixed(4, c10)
    assert bfs10["vv_coll"] == 0 and bfs10["ee_coll"] == 0 and bfs10["ve_coll"] == 3
    results.append(("NC10_ve_collision_J4", f"REJECTED mixed (vv=0, ee=0, ve_coll={bfs10['ve_coll']})"))

    # NC11: J(6,3) 8 triples avoiding point 5 (guaranteed vv/ee/ve collisions)
    c11 = list(combinations(range(5), 3))[:8]
    bfs11 = true_graph_bfs_mixed(6, c11)
    assert bfs11["ee_coll"] > 0 and bfs11["ve_coll"] > 0
    results.append(("NC11_avoid_point5_J6", f"REJECTED (ee_coll={bfs11['ee_coll']}, ve_coll={bfs11['ve_coll']})"))

    # NC12: Even-M admissibility trap on J8: valid mixed basis with distinct supports and max mult 2,
    # YET m0 = 1 (violating m1 = m2 = b, so NOT admissible for recursive PBD filling).
    assert (0, 1, 4) in j8 and (0, 4, 5) not in j8
    c12 = [(0, 4, 5) if t == (0, 1, 4) else t for t in j8]
    bfs12 = true_graph_bfs_mixed(8, c12)
    sup12 = analyze_supports(8, c12)
    assert bfs12["vv_coll"] == 0 and bfs12["ee_coll"] == 0 and bfs12["ve_coll"] == 0
    assert sup12["distinct_supports"] and max(sup12["mult_counts"]) == 2
    assert sup12["mult_counts"].get(0, 0) == 1 and not sup12["admissible"]
    results.append((
        "NC12_even_M_admissibility_trap_J8",
        f"REJECTED admissibility (valid basis, distinct=True, m0=1, adm={sup12['admissible']})",
    ))

    return results


def main():
    t0 = time.time()
    print("=== 1. Primary Witness Verification (34 files: J6..J67) ===")
    for n in PRIMARY_ORDERS:
        path = WITNESS_DIR / f"J{n}.txt"
        wn, wk, wb, triples = load_witness(path)
        expected_b = 8 if n == 6 else comb(n, 2) // 2
        assert wn == n and wk == 3 and wb == expected_b, f"{path.name}: header mismatch"
        ok_fmt, msg = validate_format(wn, wk, wb, triples)
        assert ok_fmt, f"{path.name}: {msg}"

        sup = analyze_supports(n, triples)
        assert sup["distinct_supports"], f"{path.name}: pair supports not distinct"
        if n >= 7:
            assert sup["admissible"], f"{path.name}: not admissible"
        if n >= 15:
            assert sup["r_min"] >= 9, f"{path.name}: r_min={sup['r_min']} < 9"

        # Explicit unweighted graph BFS cross-check for small orders
        bfs_note = ""
        if n <= 12:
            bfs = true_graph_bfs_mixed(n, triples)
            assert bfs["vv_coll"] == 0 and bfs["ee_coll"] == 0 and bfs["ve_coll"] == 0
            bfs_note = " [true-BFS OK]"

        # Exact mixed (V + E) verification for ALL 34 primary witnesses
        ok_exact, num_v, num_e, uniq = exact_mixed_verify(n, triples)
        assert ok_exact and uniq == num_v + num_e, f"{path.name}: mixed collision ({uniq}/{num_v+num_e})"

        if n in (6, 7, 8, 9, 10, 15, 31, 38, 42, 43, 44, 47, 50, 58, 67):
            print(
                f"  PASS {path.name:<8} n={n:<2} b={wb:<4} V={num_v:<6} E={num_e:<8} "
                f"mixed_unique={uniq:,}/{num_v+num_e:,} r_min={sup['r_min']}{bfs_note}"
            )
    print(f"All {len(PRIMARY_ORDERS)}/{len(PRIMARY_ORDERS)} primary witnesses PASSED.")

    print("\n=== 2. Recursive Construction, TD(5, m), Finite Coverage, and Tail ===")
    # TD(5, m) verification for all valid m <= 60
    valid_ms = [m for m in range(4, 61) if m % 3 != 0 and m % 4 != 2]
    for m in valid_ms:
        assert verify_td5(m), f"TD(5, {m}) failed"
    print(f"  PASS TD(5, m) exact pair-coverage verified for all {len(valid_ms)} valid m in [4, 60].")

    # Independent finite coverage enumeration on [15, 194]
    reachable = set()
    for m in range(4, 50):
        if m % 3 == 0:
            continue
        for z in (0, 1):
            if (m + z) % 4 not in (0, 1):
                continue
            for u in range(m + 1):
                if u + z not in (3, 6):
                    reachable.add(4 * m + u + z)
    uncovered = sorted(set(range(15, 195)) - reachable)
    assert uncovered == RESIDUAL_ORDERS, f"uncovered mismatch: {uncovered}"
    print(f"  PASS Finite coverage [15, 194]: exact 15 residual orders = {uncovered}")

    # Gap-free tail coverage across [195, 10000]
    tail_gaps = []
    for n in range(195, 10001):
        rec = find_reduction(n)
        if rec is None:
            tail_gaps.append(n)
        else:
            m, t, z = rec
            assert m >= 4 and m % 3 != 0 and (m + z) % 4 in (0, 1) and 0 <= t - z <= m and t not in (3, 6)
            assert m + z < n and t < n
    assert not tail_gaps, f"Tail gaps: {tail_gaps[:10]}"
    print("  PASS Tail coverage [195, 10000]: 9,806 orders checked, 0 gaps.")

    # Clean-room recursive construction replay for n = 7..250, 256, 515
    replay_orders = list(range(7, 251)) + [256, 515]
    min_r_ge15 = 10**9
    for n in replay_orders:
        triples = build_recursive(n)
        expected_b = comb(n, 2) // 2
        ok_fmt, msg = validate_format(n, 3, expected_b, triples)
        assert ok_fmt, f"recursive n={n}: {msg}"
        sup = analyze_supports(n, triples)
        assert sup["admissible"], f"recursive n={n}: not admissible"
        if n >= 15:
            assert sup["r_min"] >= 9, f"recursive n={n}: r_min={sup['r_min']} < 9"
            min_r_ge15 = min(min_r_ge15, sup["r_min"])
    print(
        f"  PASS Recursive replay: {len(replay_orders)}/{len(replay_orders)} orders "
        f"(n=7..250, 256, 515) admissible; min r_min for n>=15 is {min_r_ge15} >= 9."
    )

    # Direct exact mixed resolution check on recursively generated J(16, 3) and J(32, 3)
    for n in (16, 32):
        triples = build_recursive(n)
        ok_exact, num_v, num_e, uniq = exact_mixed_verify(n, triples)
        assert ok_exact and uniq == num_v + num_e
        print(
            f"  PASS Recursively generated J({n}, 3): b={len(triples)} "
            f"mixed_unique={uniq:,}/{num_v+num_e:,}"
        )

    print("\n=== 3. Exhaustive J(6, 3) Exclusion and Small-Order Boundary Checks ===")
    checked6, valid6 = verify_j6_exhaustive()
    print(f"  PASS Exhaustive J(6, 3): {checked6:,} 7-subsets checked, {valid6} have 15 distinct supports.")
    (e4, m4), (e5, m5) = verify_small_exact_j4_j5()
    print(f"  PASS Boundary checks: J(4, 3) edim={e4} != mdim={m4}; J(5, 3) edim={e5} == mdim={m5}.")

    print("\n=== 4. Corollary 2.4 Relaxation Check at J(10, 3) ===")
    c_ok, missing, bfs10 = verify_relaxation10()
    print(
        f"  PASS relaxation10.txt: {c_ok}/360 Corollary 2.4 constraints satisfied, "
        f"{len(missing)} disjoint missing pairs {missing}, "
        f"{bfs10['e_unique']}/1,260 unique edges ({bfs10['ee_coll']} colliding edge pairs)."
    )

    print("\n=== 5. Hostile Negative Controls (12 Cases) ===")
    nc_results = run_negative_controls()
    for name, status in nc_results:
        print(f"  PASS {name}: {status}")

    elapsed = time.time() - t0
    print(f"\nALL VERIFICATION CHECKS PASSED in {elapsed:.2f}s.")


if __name__ == "__main__":
    main()
