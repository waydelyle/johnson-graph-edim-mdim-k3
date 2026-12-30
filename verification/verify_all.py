#!/usr/bin/env python3
"""Self-contained clean-room verifier for J(n, 3) edge and mixed metric dimension.

Verifies:
1. Strict JSON metadata check on .zenodo.json (closed schema, non-finite/duplicate-key rejection).
2. All 34 primary witness files (J6.txt .. J67.txt) plus witness directory inventory:
   - Strict canonical integer syntax, header, distinctness, and pair-support admissibility checks.
   - Explicit unweighted graph BFS cross-checked against d(A, B) = 3 - |A cap B| for J6..J12.
   - Exact mixed (vertex + edge) signature distinctness for all 34 primary witnesses
     up to J(67, 3) (4,646,785 mutually distinct mixed signatures).
3. Clean-room recursive construction replay (using only orders 0, 1, 2, 4, 5 and
   the 23 minimal base files J7..J14 + 15 residual orders):
   - Admissibility & r_min >= 9 (for n >= 15) across all n in [7, 250] plus 256, 515.
   - Direct exact mixed resolution check on recursively generated J(16, 3) and J(32, 3).
   - Independent finite residual enumeration on [15, 194].
   - TD(5, m) verification for all valid m <= 60.
   - Gap-free tail coverage across [195, 10000].
4. Exhaustive 77,520 seven-subset exclusion of b = 7 at J(6, 3), plus exact checks
   of J(4, 3) (edim = 3 != 4 = mdim) and J(5, 3) (edim = mdim = 8).
5. Verification of witnesses/relaxation10.txt (360/360 Corollary 2.4 constraints,
   5 disjoint absent pairs, 10 colliding edge pairs).
6. Strict validation of data/dead_end_ledger.csv bound to independently recomputed
   witness and recursive verification metrics across all 193 rows.
7. Comprehensive -O-safe negative controls (mathematical, parser, JSON, CSV, schema,
   and compensating-edit probes).
"""

import argparse
from collections import Counter, defaultdict, deque
import csv
import hashlib
import io
from itertools import combinations
import json
import math
from math import comb
from pathlib import Path
import random
import re
import sys
import tempfile
import time

REPO_ROOT = Path(__file__).resolve().parent.parent
WITNESS_DIR = REPO_ROOT / "witnesses"

PRIMARY_ORDERS = [
    6, 7, 8, 9, 10, 11, 12, 13, 14, 15,
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
    26, 27, 28, 29, 30, 31, 38, 42, 43, 44,
    47, 50, 58, 67,
]
PRIMARY_SET = frozenset(PRIMARY_ORDERS)

RESIDUAL_ORDERS = [15, 19, 23, 26, 27, 28, 31, 38, 42, 43, 44, 47, 50, 58, 67]
MINIMAL_BASE_ORDERS = frozenset(range(7, 15)) | frozenset(RESIDUAL_ORDERS)
LEDGER_NUMERIC_ORDERS = list(range(6, 196)) + [256, 515]

EXPECTED_WITNESS_FILES = frozenset(
    [f"J{n}.txt" for n in PRIMARY_ORDERS] + ["relaxation10.txt"]
)

EXPECTED_LEDGER_HEADER = [
    "graph",
    "parameter",
    "prior_evidence",
    "exact_result",
    "direct_BFS_edges",
    "direct_mixed_unique",
    "witness",
    "search_notes",
    "recursive_check",
    "source",
]

EXPECTED_LEDGER_SOURCE = (
    "https://www.iam.fmph.uniba.sk/amuc/ojs/index.php/amuc/article/download/2321/1112"
)

ZENODO_TOP_KEYS = frozenset({
    "title",
    "description",
    "upload_type",
    "version",
    "license",
    "creators",
    "keywords",
    "related_identifiers",
})
ZENODO_CREATOR_KEYS = frozenset({"name", "affiliation", "orcid"})
ZENODO_RELATED_KEYS = frozenset({"identifier", "relation", "scheme"})

_CANON_INT_RE = re.compile(r"^(?:0|[1-9][0-9]*)$")
_SEMVER_RE = re.compile(r"^v(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)$")
_ORCID_RE = re.compile(r"^[0-9]{4}-[0-9]{4}-[0-9]{4}-[0-9]{3}[0-9X]$")
_FORBIDDEN_TEXT_VALUES = frozenset({
    "nan", "+nan", "-nan",
    "inf", "+inf", "-inf",
    "infinity", "+infinity", "-infinity",
    "true", "false", "null", "none",
})
_FORBIDDEN_EMBEDDED_RE = re.compile(
    r"(?<![A-Za-z0-9_])(?:nan|infinity|-infinity|\+infinity|inf|-inf|\+inf)(?![A-Za-z0-9_])",
    re.IGNORECASE,
)
_FORBIDDEN_LINE_CHARS = ("\x00", "\r", "\x0b", "\x0c", "\x85", "\u2028", "\u2029")
EXPECTED_RELEASE_VERSION = "v1.0.1"


def _valid_orcid_checksum(orcid: str) -> bool:
    digits = orcid.replace("-", "")
    if len(digits) != 16:
        return False
    total = 0
    for ch in digits[:15]:
        if not ch.isdigit():
            return False
        total = (total + int(ch)) * 2
    rem = total % 11
    res = (12 - rem) % 11
    expected = "X" if res == 10 else str(res)
    return digits[15] == expected


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _is_strict_int(val) -> bool:
    return type(val) is int


def _is_strict_finite_number(val) -> bool:
    if type(val) is int:
        return True
    if type(val) is float:
        return math.isfinite(val)
    return False


def _python_subproc_flags() -> list[str]:
    flags = ["-B"]
    if sys.flags.optimize >= 2:
        flags.append("-OO")
    elif sys.flags.optimize == 1:
        flags.append("-O")
    return flags


def _strict_parse_json_constant(token: str):
    raise ValueError(f"Non-standard JSON constant rejected: {token!r}")


def _strict_parse_json_int(token: str) -> int:
    val = int(token)
    if token.startswith("-") and val == 0:
        raise ValueError(f"Signed zero integer rejected in JSON: {token!r}")
    return val


def _strict_parse_json_float(token: str) -> float:
    val = float(token)
    if not math.isfinite(val):
        raise ValueError(f"Non-finite float overflow rejected in JSON: {token!r}")
    if val == 0.0:
        if token.startswith("-") or math.copysign(1.0, val) < 0.0:
            raise ValueError(f"Signed zero float rejected in JSON: {token!r}")
        mantissa = token.lower().split("e", 1)[0]
        if any(ch in "123456789" for ch in mantissa):
            raise ValueError(f"Float underflow to zero rejected in JSON: {token!r}")
    return val


def _strict_object_pairs_hook(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"Duplicate JSON object key rejected: {key!r}")
        obj[key] = value
    return obj


def loads_json_strict(raw: str, label: str = "json"):
    _require(type(raw) is str, f"{label}: JSON input must be str")
    _require("\x00" not in raw, f"{label}: NUL byte rejected")
    _require(raw.strip() != "", f"{label}: empty JSON input")
    return json.loads(
        raw,
        parse_constant=_strict_parse_json_constant,
        parse_int=_strict_parse_json_int,
        parse_float=_strict_parse_json_float,
        object_pairs_hook=_strict_object_pairs_hook,
    )


def load_json_strict(path: Path):
    _require(path.is_file(), f"{path}: missing JSON file")
    raw = path.read_text(encoding="utf-8")
    return loads_json_strict(raw, label=path.name)


def dumps_json_strict(obj) -> str:
    return json.dumps(obj, allow_nan=False, indent=2)


def _require_nonempty_clean_str(val, label: str) -> str:
    _require(type(val) is str, f"{label}: expected str, got {type(val).__name__}")
    _require("\x00" not in val, f"{label}: NUL byte rejected")
    _require(not any(0xD800 <= ord(ch) <= 0xDFFF for ch in val), f"{label}: unpaired UTF-16 surrogate rejected")
    _require(val == val.strip() and val != "", f"{label}: empty or padded string")
    _require(
        val.lower() not in _FORBIDDEN_TEXT_VALUES,
        f"{label}: forbidden literal value {val!r}",
    )
    _require(
        _FORBIDDEN_EMBEDDED_RE.search(val) is None,
        f"{label}: forbidden non-finite token in {val!r}",
    )
    return val


def _parse_canon_nonneg_int(token: str, label: str) -> int:
    _require(type(token) is str, f"{label}: expected str token")
    _require(
        _CANON_INT_RE.fullmatch(token) is not None,
        f"{label}: non-canonical integer token {token!r}",
    )
    val = int(token)
    _require(_is_strict_int(val), f"{label}: parsed value is not int")
    return val


def verify_zenodo_metadata(path: Path):
    data = load_json_strict(path)
    _require(type(data) is dict, f"{path.name}: top-level JSON must be object")
    keys = set(data.keys())
    extra = sorted(keys - ZENODO_TOP_KEYS)
    missing = sorted(ZENODO_TOP_KEYS - keys)
    _require(not extra and not missing, f"{path.name}: key mismatch extra={extra} missing={missing}")

    _require_nonempty_clean_str(data["title"], f"{path.name}.title")
    _require_nonempty_clean_str(data["description"], f"{path.name}.description")
    upload_type = _require_nonempty_clean_str(data["upload_type"], f"{path.name}.upload_type")
    _require(upload_type == "software", f"{path.name}: unexpected upload_type {upload_type!r}")
    version = _require_nonempty_clean_str(data["version"], f"{path.name}.version")
    _require(_SEMVER_RE.fullmatch(version) is not None, f"{path.name}: invalid version {version!r}")
    _require(version == EXPECTED_RELEASE_VERSION, f"{path.name}: expected version {EXPECTED_RELEASE_VERSION!r}, got {version!r}")
    lic = _require_nonempty_clean_str(data["license"], f"{path.name}.license")
    _require(lic == "MIT", f"{path.name}: unexpected license {lic!r}")

    creators = data["creators"]
    _require(type(creators) is list and len(creators) == 1, f"{path.name}: expected single creator, got {len(creators) if type(creators) is list else type(creators).__name__}")
    for idx, creator in enumerate(creators):
        _require(type(creator) is dict, f"{path.name}.creators[{idx}]: must be object")
        _require(
            set(creator.keys()) == ZENODO_CREATOR_KEYS,
            f"{path.name}.creators[{idx}]: key mismatch {sorted(creator.keys())}",
        )
        _require_nonempty_clean_str(creator["name"], f"{path.name}.creators[{idx}].name")
        _require_nonempty_clean_str(creator["affiliation"], f"{path.name}.creators[{idx}].affiliation")
        orcid = _require_nonempty_clean_str(creator["orcid"], f"{path.name}.creators[{idx}].orcid")
        _require(_ORCID_RE.fullmatch(orcid) is not None, f"{path.name}.creators[{idx}]: bad orcid {orcid!r}")
        _require(_valid_orcid_checksum(orcid), f"{path.name}.creators[{idx}]: invalid ORCID checksum {orcid!r}")
    _require(
        creators[0]["orcid"] == "0009-0002-3379-4540",
        f"{path.name}: primary creator ORCID mismatch",
    )

    keywords = data["keywords"]
    _require(type(keywords) is list and len(keywords) >= 1, f"{path.name}: keywords must be non-empty list")
    seen_kw = set()
    for idx, kw in enumerate(keywords):
        clean_kw = _require_nonempty_clean_str(kw, f"{path.name}.keywords[{idx}]")
        _require(clean_kw not in seen_kw, f"{path.name}: duplicate keyword {clean_kw!r}")
        seen_kw.add(clean_kw)

    rel_ids = data["related_identifiers"]
    _require(type(rel_ids) is list and len(rel_ids) >= 1, f"{path.name}: related_identifiers must be non-empty list")
    seen_rel = set()
    for idx, rel in enumerate(rel_ids):
        _require(type(rel) is dict, f"{path.name}.related_identifiers[{idx}]: must be object")
        _require(
            set(rel.keys()) == ZENODO_RELATED_KEYS,
            f"{path.name}.related_identifiers[{idx}]: key mismatch {sorted(rel.keys())}",
        )
        ident = _require_nonempty_clean_str(rel["identifier"], f"{path.name}.related_identifiers[{idx}].identifier")
        relation = _require_nonempty_clean_str(rel["relation"], f"{path.name}.related_identifiers[{idx}].relation")
        scheme = _require_nonempty_clean_str(rel["scheme"], f"{path.name}.related_identifiers[{idx}].scheme")
        key = (scheme, ident, relation)
        _require(key not in seen_rel, f"{path.name}: duplicate related_identifier {key!r}")
        seen_rel.add(key)

    return data


def parse_witness_text(raw: str, label: str = "witness"):
    _require(type(raw) is str, f"{label}: witness text must be str")
    for bad_ch in _FORBIDDEN_LINE_CHARS:
        _require(bad_ch not in raw, f"{label}: forbidden control or line-separator character {bad_ch!r} rejected")
    _require(raw != "", f"{label}: empty witness file")
    lines = raw[:-1].split("\n") if raw.endswith("\n") else raw.split("\n")
    _require(len(lines) >= 2, f"{label}: expected header and at least one triple row")

    header_parts = lines[0].split(" ")
    _require(len(header_parts) == 3, f"{label}: malformed header {lines[0]!r}")
    n = _parse_canon_nonneg_int(header_parts[0], f"{label}:header.n")
    k = _parse_canon_nonneg_int(header_parts[1], f"{label}:header.k")
    b = _parse_canon_nonneg_int(header_parts[2], f"{label}:header.b")

    triples = []
    for row_idx, line in enumerate(lines[1:]):
        _require(line != "", f"{label}: blank line at row {row_idx}")
        parts = line.split(" ")
        _require(len(parts) == 3, f"{label}: row {row_idx} expected 3 space-separated tokens")
        t = (
            _parse_canon_nonneg_int(parts[0], f"{label}:row[{row_idx}][0]"),
            _parse_canon_nonneg_int(parts[1], f"{label}:row[{row_idx}][1]"),
            _parse_canon_nonneg_int(parts[2], f"{label}:row[{row_idx}][2]"),
        )
        triples.append(t)
    return n, k, b, triples


def load_witness(path: Path):
    _require(path.is_file(), f"{path}: missing witness file")
    raw = path.read_bytes().decode("utf-8")
    return parse_witness_text(raw, label=path.name)


def validate_format(n, k, b, triples):
    if not (_is_strict_int(n) and _is_strict_int(k) and _is_strict_int(b)):
        return False, "header values must be strict int (non-bool, non-float)"
    if n < 4:
        return False, f"expected n >= 4, got {n}"
    if k != 3:
        return False, f"expected k=3, got {k}"
    if b <= 0:
        return False, f"expected b > 0, got {b}"
    if not isinstance(triples, (list, tuple)):
        return False, "triples must be list or tuple"
    if len(triples) != b:
        return False, f"header b={b} != {len(triples)} rows"
    seen = set()
    for idx, t in enumerate(triples):
        if not isinstance(t, (list, tuple)) or len(t) != 3:
            return False, f"row {idx}: invalid triple container or length"
        a, b_pt, c = t
        if not (_is_strict_int(a) and _is_strict_int(b_pt) and _is_strict_int(c)):
            return False, f"row {idx}: non-int coordinate in {t!r}"
        if not (0 <= a < b_pt < c < n):
            return False, f"row {idx}: invalid sorted triple {t} for n={n}"
        key = (a, b_pt, c)
        if key in seen:
            return False, f"row {idx}: duplicate triple {key}"
        seen.add(key)
    return True, "ok"


def analyze_supports(n, triples):
    _require(_is_strict_int(n) and n >= 3, f"analyze_supports: invalid n={n!r}")
    pair_to_idx = defaultdict(list)
    deg = [0] * n
    for idx, t in enumerate(triples):
        _require(len(t) == 3, f"analyze_supports: row {idx} invalid length")
        a, b_pt, c = t
        _require(
            _is_strict_int(a) and _is_strict_int(b_pt) and _is_strict_int(c)
            and 0 <= a < b_pt < c < n,
            f"analyze_supports: row {idx} invalid triple {t!r} for n={n}",
        )
        deg[a] += 1
        deg[b_pt] += 1
        deg[c] += 1
        pair_to_idx[(a, b_pt)].append(idx)
        pair_to_idx[(a, c)].append(idx)
        pair_to_idx[(b_pt, c)].append(idx)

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
    _require(_is_strict_int(n) and n >= 4, f"true_graph_bfs_mixed: invalid n={n!r}")
    verts = list(combinations(range(n), 3))
    v_index = {v: i for i, v in enumerate(verts)}
    num_v = len(verts)

    adj = [[] for _ in range(num_v)]
    edges = []
    pair_buckets = defaultdict(list)
    for i, (a, b_pt, c) in enumerate(verts):
        pair_buckets[(a, b_pt)].append(i)
        pair_buckets[(a, c)].append(i)
        pair_buckets[(b_pt, c)].append(i)
    for bucket in pair_buckets.values():
        for i in range(len(bucket)):
            u = bucket[i]
            for j in range(i + 1, len(bucket)):
                w = bucket[j]
                adj[u].append(w)
                adj[w].append(u)
                edges.append((u, w) if u < w else (w, u))
    edges.sort()
    _require(num_v == comb(n, 3), f"J({n},3) vertex count mismatch")
    _require(len(edges) == 6 * comb(n, 4), f"J({n},3) edge count mismatch")

    b = len(triples)
    dists = []
    for lm in triples:
        _require(lm in v_index, f"landmark {lm!r} is not a vertex of J({n},3)")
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
            _require(
                dist[idx] == expected,
                f"BFS distance mismatch at J({n},3): lm={lm}, v={v}, "
                f"bfs={dist[idx]}, formula={expected}",
            )
        dists.append(dist)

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
    _require(_is_strict_int(n) and n >= 4, f"exact_mixed_verify: invalid n={n!r}")
    b = len(triples)
    rng = random.Random(seed + n * 1009 + b)
    weights = [rng.getrandbits(128) for _ in range(b)]

    h_pt = [0] * n
    h_pair = [[0] * n for _ in range(n)]
    for idx, t in enumerate(triples):
        _require(len(t) == 3, f"exact_mixed_verify: row {idx} invalid length")
        x, y, z = t
        _require(
            _is_strict_int(x) and _is_strict_int(y) and _is_strict_int(z)
            and 0 <= x < y < z < n,
            f"exact_mixed_verify: row {idx} invalid triple {t!r} for n={n}",
        )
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
    for a in range(n - 2):
        ha = h_pt[a]
        for b_pt in range(a + 1, n - 1):
            hab = ha + h_pt[b_pt]
            for c in range(b_pt + 1, n):
                add(hab + h_pt[c])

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


class RecursiveBuilder:
    """Scoped recursive builder bound to a specific witness directory."""

    def __init__(self, witness_dir: Path):
        self.witness_dir = witness_dir
        self._cache = {}

    def build(self, n: int):
        if n in self._cache:
            return self._cache[n]
        result = self._build_uncached(n)
        self._cache[n] = result
        return result

    def _build_uncached(self, n: int):
        _require(_is_strict_int(n) and n >= 0, f"Invalid recursive order {n!r}")
        if n in (0, 1, 2):
            return ()
        if n == 4:
            return ((0, 1, 2), (0, 1, 3), (0, 2, 3))
        if n == 5:
            return tuple(
                sorted(tuple(sorted((i, (i + 1) % 5, (i + 2) % 5))) for i in range(5))
            )
        if n in (3, 6):
            raise ValueError(f"Order {n} has no admissible family")

        rec = find_reduction(n) if n >= 15 else None
        if rec is None:
            _require(n in MINIMAL_BASE_ORDERS, f"Unexpected uncovered order {n}")
            path = self.witness_dir / f"J{n}.txt"
            wn, wk, wb, triples = load_witness(path)
            _require(
                (wn, wk, wb) == (n, 3, comb(n, 2) // 2),
                f"{path.name}: base witness header mismatch",
            )
            ok_fmt, msg = validate_format(wn, wk, wb, triples)
            _require(ok_fmt, f"{path.name}: {msg}")
            sup = analyze_supports(n, triples)
            _require(sup["admissible"], f"{path.name}: base witness is not admissible")
            return tuple(triples)

        m, t, z = rec
        out = []

        def add_filled(pts):
            sub = self.build(len(pts))
            for a, b_pt, c in sub:
                out.append(tuple(sorted((pts[a], pts[b_pt], pts[c]))))

        for i in range(4):
            grp = list(range(m * i, m * (i + 1)))
            if z:
                grp.append(n - 1)
            add_filled(grp)

        add_filled(list(range(4 * m, n)))

        u = t - z
        for x in range(m):
            for y in range(m):
                row = td5_row(m, x, y)
                block = [i * m + row[i] for i in range(4)]
                if row[4] < u:
                    block.append(4 * m + row[4])
                add_filled(block)

        return tuple(sorted(out))


_DEFAULT_BUILDER = RecursiveBuilder(WITNESS_DIR)


def build_recursive(n: int, witness_dir: Path | None = None):
    """Construct an admissible triple family for order n using ONLY orders 0,1,2,4,5
    and the 23 minimal base witness files (J7..J14 and the 15 residual orders).
    """
    if witness_dir is None or witness_dir == WITNESS_DIR:
        return _DEFAULT_BUILDER.build(n)
    return RecursiveBuilder(witness_dir).build(n)


def verify_j6_exhaustive():
    """Exhaustively check all C(20, 7) = 77,520 seven-subsets of V(J(6, 3))."""
    verts = list(combinations(range(6), 3))
    pair_idx = {p: i for i, p in enumerate(combinations(range(6), 2))}
    v_pairs = [
        (pair_idx[(a, b_pt)], pair_idx[(a, c)], pair_idx[(b_pt, c)])
        for (a, b_pt, c) in verts
    ]
    checked = 0
    valid = 0
    for comb7 in combinations(range(20), 7):
        checked += 1
        sup = [0] * 15
        for bit_idx, v in enumerate(comb7):
            bit = 1 << bit_idx
            p0, p1, p2 = v_pairs[v]
            sup[p0] |= bit
            sup[p1] |= bit
            sup[p2] |= bit
        if len(set(sup)) == 15:
            valid += 1
    _require(checked == 77520 and valid == 0, f"J(6,3) exhaustive mismatch: checked={checked}, valid={valid}")
    return checked, valid


def verify_small_exact_j4_j5():
    """Verify J(4, 3): edim = 3 != mdim = 4, and J(5, 3): edim = mdim = 8."""
    verts4 = list(combinations(range(4), 3))
    edim4 = mdim4 = None
    for b in range(1, 5):
        for sub in combinations(verts4, b):
            res = true_graph_bfs_mixed(4, list(sub))
            if res["ee_coll"] == 0 and edim4 is None:
                edim4 = b
            if res["vv_coll"] == 0 and res["ee_coll"] == 0 and res["ve_coll"] == 0 and mdim4 is None:
                mdim4 = b
    _require(edim4 == 3 and mdim4 == 4, f"J(4,3) expected (3,4), got ({edim4},{mdim4})")

    verts5 = list(combinations(range(5), 3))
    b7_edge_ok = False
    for sub in combinations(verts5, 7):
        res = true_graph_bfs_mixed(5, list(sub))
        if res["ee_coll"] == 0:
            b7_edge_ok = True
            break
    _require(not b7_edge_ok, "J(5,3) unexpectedly had a 7-element edge resolving set")
    b8_mixed_ok = False
    for sub in combinations(verts5, 8):
        res = true_graph_bfs_mixed(5, list(sub))
        if res["vv_coll"] == 0 and res["ee_coll"] == 0 and res["ve_coll"] == 0:
            b8_mixed_ok = True
            break
    _require(b8_mixed_ok, "J(5,3) failed to find an 8-element mixed resolving set")
    return (edim4, mdim4), (8, 8)


def verify_relaxation10(witness_dir: Path = WITNESS_DIR):
    """Verify witnesses/relaxation10.txt satisfies all 360 Corollary 2.4 constraints
    and fails BFS with exactly 10 colliding edge pairs.
    """
    path = witness_dir / "relaxation10.txt"
    n, k, b, triples = load_witness(path)
    _require((n, k, b) == (10, 3, 20), f"{path.name}: expected header (10, 3, 20), got {(n, k, b)}")
    ok_fmt, msg = validate_format(n, k, b, triples)
    _require(ok_fmt, f"{path.name}: {msg}")

    sets = [set(t) for t in triples]
    constraints_ok = 0
    for z in range(10):
        others = [x for x in range(10) if x != z]
        for a, b_pt in combinations(others, 2):
            if any((z in s) and ((a in s) != (b_pt in s)) for s in sets):
                constraints_ok += 1
    _require(constraints_ok == 360, f"expected 360 constraints, got {constraints_ok}")

    missing = [p for p in combinations(range(10), 2) if not any(set(p) <= s for s in sets)]
    _require(len(missing) == 5, f"expected 5 missing pairs, got {missing}")
    flat = [x for p in missing for x in p]
    _require(len(set(flat)) == 10, "missing pairs not pairwise disjoint")

    bfs = true_graph_bfs_mixed(10, triples)
    _require(bfs["V"] == 120 and bfs["E"] == 1260, "J(10,3) graph size mismatch")
    _require(bfs["v_unique"] == 120, f"expected 120 unique vertices, got {bfs['v_unique']}")
    _require(bfs["e_unique"] == 1250, f"expected 1250 unique edges, got {bfs['e_unique']}")
    _require(bfs["ee_coll"] == 10, f"expected 10 colliding edge pairs, got {bfs['ee_coll']}")
    _require(bfs["vv_coll"] == 0 and bfs["ve_coll"] == 0, "unexpected vv or ve collisions")
    _require(bfs["mixed_unique"] == 1370, f"expected 1370 mixed unique, got {bfs['mixed_unique']}")

    ok_exact, num_v, num_e, uniq_exact = exact_mixed_verify(10, triples)
    _require(
        (not ok_exact) and num_v == 120 and num_e == 1260 and uniq_exact == 1370,
        f"exact_mixed_verify disagreed on relaxation10.txt: ok={ok_exact}, uniq={uniq_exact}",
    )
    return constraints_ok, missing, bfs


def verify_primary_witnesses(witness_dir: Path, verbose: bool = True):
    """Verify witness directory inventory and all 34 primary witness files."""
    _require(witness_dir.is_dir(), f"{witness_dir}: missing witnesses directory")
    actual_files = {p.name for p in witness_dir.iterdir() if p.is_file()}
    missing_files = sorted(EXPECTED_WITNESS_FILES - actual_files)
    extra_files = sorted(actual_files - EXPECTED_WITNESS_FILES)
    _require(
        not missing_files and not extra_files,
        f"witnesses/ inventory mismatch: missing={missing_files}, extra={extra_files}",
    )

    primary_metrics = {}
    for n in PRIMARY_ORDERS:
        path = witness_dir / f"J{n}.txt"
        wn, wk, wb, triples = load_witness(path)
        expected_b = 8 if n == 6 else comb(n, 2) // 2
        _require(
            wn == n and wk == 3 and wb == expected_b,
            f"{path.name}: header mismatch got {(wn, wk, wb)}, expected {(n, 3, expected_b)}",
        )
        ok_fmt, msg = validate_format(wn, wk, wb, triples)
        _require(ok_fmt, f"{path.name}: {msg}")

        sup = analyze_supports(n, triples)
        _require(sup["distinct_supports"], f"{path.name}: pair supports not distinct")
        if n == 6:
            _require(
                sup["mult_counts"].get(0, 0) <= 1 and max(sup["mult_counts"]) <= 2,
                f"{path.name}: unexpected pair multiplicity profile {sup['mult_counts']}",
            )
        else:
            _require(sup["admissible"], f"{path.name}: not admissible")
        if n >= 15:
            _require(sup["r_min"] >= 9, f"{path.name}: r_min={sup['r_min']} < 9")

        bfs_note = ""
        if n <= 12:
            bfs = true_graph_bfs_mixed(n, triples)
            _require(
                bfs["vv_coll"] == 0 and bfs["ee_coll"] == 0 and bfs["ve_coll"] == 0,
                f"{path.name}: true BFS collision detected",
            )
            _require(
                bfs["v_unique"] == comb(n, 3)
                and bfs["e_unique"] == 6 * comb(n, 4)
                and bfs["mixed_unique"] == comb(n, 3) + 6 * comb(n, 4),
                f"{path.name}: true BFS unique count mismatch",
            )
            bfs_note = " [true-BFS OK]"

        ok_exact, num_v, num_e, uniq = exact_mixed_verify(n, triples)
        _require(
            ok_exact and num_v == comb(n, 3) and num_e == 6 * comb(n, 4) and uniq == num_v + num_e,
            f"{path.name}: mixed collision ({uniq}/{num_v + num_e})",
        )

        primary_metrics[n] = {
            "b": wb,
            "V": num_v,
            "E": num_e,
            "mixed_unique": uniq,
            "r_min": sup["r_min"],
            "admissible": sup["admissible"],
        }

        if verbose and n in (6, 7, 8, 9, 10, 15, 31, 38, 42, 43, 44, 47, 50, 58, 67):
            print(
                f"  PASS {path.name:<8} n={n:<2} b={wb:<4} V={num_v:<6} E={num_e:<8} "
                f"mixed_unique={uniq:,}/{num_v + num_e:,} r_min={sup['r_min']}{bfs_note}"
            )
    return primary_metrics


def verify_recursive_construction(witness_dir: Path, verbose: bool = True):
    """Verify TD(5, m), finite coverage, infinite tail, and recursive replay."""
    valid_ms = [m for m in range(4, 61) if m % 3 != 0 and m % 4 != 2]
    for m in valid_ms:
        _require(verify_td5(m), f"TD(5, {m}) failed")
    if verbose:
        print(f"  PASS TD(5, m) exact pair-coverage verified for all {len(valid_ms)} valid m in [4, 60].")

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
    _require(uncovered == RESIDUAL_ORDERS, f"uncovered mismatch: {uncovered}")
    if verbose:
        print(f"  PASS Finite coverage [15, 194]: exact 15 residual orders = {uncovered}")

    tail_gaps = []
    for n in range(195, 10001):
        rec = find_reduction(n)
        if rec is None:
            tail_gaps.append(n)
        else:
            m, t, z = rec
            _require(
                m >= 4 and m % 3 != 0 and (m + z) % 4 in (0, 1)
                and 0 <= t - z <= m and t not in (3, 6),
                f"Invalid reduction at n={n}: {(m, t, z)}",
            )
            _require(m + z < n and t < n, f"Non-decreasing reduction at n={n}: {(m, t, z)}")
    _require(not tail_gaps, f"Tail gaps: {tail_gaps[:10]}")
    if verbose:
        print("  PASS Tail coverage [195, 10000]: 9,806 orders checked, 0 gaps.")

    builder = RecursiveBuilder(witness_dir)
    replay_orders = list(range(7, 251)) + [256, 515]
    recursive_metrics = {}
    min_r_ge15 = 10**9
    for n in replay_orders:
        triples = builder.build(n)
        expected_b = comb(n, 2) // 2
        ok_fmt, msg = validate_format(n, 3, expected_b, triples)
        _require(ok_fmt, f"recursive n={n}: {msg}")
        sup = analyze_supports(n, triples)
        _require(sup["admissible"], f"recursive n={n}: not admissible")
        if n >= 15:
            _require(sup["r_min"] >= 9, f"recursive n={n}: r_min={sup['r_min']} < 9")
            min_r_ge15 = min(min_r_ge15, sup["r_min"])
        recursive_metrics[n] = {
            "b": len(triples),
            "r_min": sup["r_min"],
            "admissible": sup["admissible"],
        }
    if verbose:
        print(
            f"  PASS Recursive replay: {len(replay_orders)}/{len(replay_orders)} orders "
            f"(n=7..250, 256, 515) admissible; min r_min for n>=15 is {min_r_ge15} >= 9."
        )

    for n in (16, 32):
        triples = builder.build(n)
        ok_exact, num_v, num_e, uniq = exact_mixed_verify(n, triples)
        _require(
            ok_exact and num_v == comb(n, 3) and num_e == 6 * comb(n, 4) and uniq == num_v + num_e,
            f"Recursively generated J({n}, 3) failed mixed check ({uniq}/{num_v + num_e})",
        )
        if verbose:
            print(
                f"  PASS Recursively generated J({n}, 3): b={len(triples)} "
                f"mixed_unique={uniq:,}/{num_v + num_e:,}"
            )
    return recursive_metrics


EXPECTED_LEDGER_PROSE_HASHES = {
    'J(6,3)': '41d89f01e9785dbc',
    'J(7,3)': '3ce9a71d31e89d1e',
    'J(8,3)': '1535237fb4e49bd7',
    'J(9,3)': '8bd9c10b00e9b312',
    'J(10,3)': '141dbffa57790a36',
    'J(11,3)': 'acd41ce18185b5c0',
    'J(12,3)': '7ad91322fe85f499',
    'J(13,3)': '4331605afdd57350',
    'J(14,3)': '5b966dca54e50064',
    'J(15,3)': 'f49b24e18c65d10b',
    'J(16,3)': '9f569e49718c6e69',
    'J(17,3)': '4331605afdd57350',
    'J(18,3)': '383bd4a65386d30e',
    'J(19,3)': 'f256ad2fa6b5b7a2',
    'J(20,3)': 'e4deb753bc881e27',
    'J(21,3)': '700b45c851043427',
    'J(22,3)': 'cadc444a961cc5b5',
    'J(23,3)': '83818b0fd01e6e63',
    'J(24,3)': 'da6c5d78979d5523',
    'J(25,3)': '4331605afdd57350',
    'J(26,3)': '63d9e57597c97c8e',
    'J(27,3)': '10e92abf25340168',
    'J(28,3)': '5b57ce7d3006d561',
    'J(29,3)': '4331605afdd57350',
    'J(30,3)': '2c76908d0bb2daa7',
    'J(31,3)': 'feb11c7b50278459',
    'J(32,3)': '67a24890f1a5c161',
    'J(33,3)': '67a24890f1a5c161',
    'J(34,3)': '67a24890f1a5c161',
    'J(35,3)': '67a24890f1a5c161',
    'J(36,3)': '67a24890f1a5c161',
    'J(37,3)': '67a24890f1a5c161',
    'J(38,3)': '967e3faab3ed0d24',
    'J(39,3)': '67a24890f1a5c161',
    'J(40,3)': '67a24890f1a5c161',
    'J(41,3)': '67a24890f1a5c161',
    'J(42,3)': '7a936e2fd828ebd2',
    'J(43,3)': 'a61dd6746c4c33bc',
    'J(44,3)': 'e4316f806d6e90a6',
    'J(45,3)': '67a24890f1a5c161',
    'J(46,3)': '67a24890f1a5c161',
    'J(47,3)': 'f4782ea71bbc5d35',
    'J(48,3)': '67a24890f1a5c161',
    'J(49,3)': '67a24890f1a5c161',
    'J(50,3)': '277f9c20c2de2b3a',
    'J(51,3)': '67a24890f1a5c161',
    'J(52,3)': '67a24890f1a5c161',
    'J(53,3)': '67a24890f1a5c161',
    'J(54,3)': '67a24890f1a5c161',
    'J(55,3)': '67a24890f1a5c161',
    'J(56,3)': '67a24890f1a5c161',
    'J(57,3)': '67a24890f1a5c161',
    'J(58,3)': '340994c51cad8f65',
    'J(59,3)': '67a24890f1a5c161',
    'J(60,3)': '67a24890f1a5c161',
    'J(61,3)': '67a24890f1a5c161',
    'J(62,3)': '67a24890f1a5c161',
    'J(63,3)': '67a24890f1a5c161',
    'J(64,3)': '67a24890f1a5c161',
    'J(65,3)': '67a24890f1a5c161',
    'J(66,3)': '67a24890f1a5c161',
    'J(67,3)': '1709335a9f46f07f',
    'J(68,3)': '67a24890f1a5c161',
    'J(69,3)': '67a24890f1a5c161',
    'J(70,3)': '67a24890f1a5c161',
    'J(71,3)': '67a24890f1a5c161',
    'J(72,3)': '67a24890f1a5c161',
    'J(73,3)': '67a24890f1a5c161',
    'J(74,3)': '67a24890f1a5c161',
    'J(75,3)': '67a24890f1a5c161',
    'J(76,3)': '67a24890f1a5c161',
    'J(77,3)': '67a24890f1a5c161',
    'J(78,3)': '67a24890f1a5c161',
    'J(79,3)': '67a24890f1a5c161',
    'J(80,3)': '67a24890f1a5c161',
    'J(81,3)': '67a24890f1a5c161',
    'J(82,3)': '67a24890f1a5c161',
    'J(83,3)': '67a24890f1a5c161',
    'J(84,3)': '67a24890f1a5c161',
    'J(85,3)': '67a24890f1a5c161',
    'J(86,3)': '67a24890f1a5c161',
    'J(87,3)': '67a24890f1a5c161',
    'J(88,3)': '67a24890f1a5c161',
    'J(89,3)': '67a24890f1a5c161',
    'J(90,3)': '67a24890f1a5c161',
    'J(91,3)': '67a24890f1a5c161',
    'J(92,3)': '67a24890f1a5c161',
    'J(93,3)': '67a24890f1a5c161',
    'J(94,3)': '67a24890f1a5c161',
    'J(95,3)': '67a24890f1a5c161',
    'J(96,3)': '67a24890f1a5c161',
    'J(97,3)': '67a24890f1a5c161',
    'J(98,3)': '67a24890f1a5c161',
    'J(99,3)': '67a24890f1a5c161',
    'J(100,3)': '67a24890f1a5c161',
    'J(101,3)': '67a24890f1a5c161',
    'J(102,3)': '67a24890f1a5c161',
    'J(103,3)': '67a24890f1a5c161',
    'J(104,3)': '67a24890f1a5c161',
    'J(105,3)': '67a24890f1a5c161',
    'J(106,3)': '67a24890f1a5c161',
    'J(107,3)': '67a24890f1a5c161',
    'J(108,3)': '67a24890f1a5c161',
    'J(109,3)': '67a24890f1a5c161',
    'J(110,3)': '67a24890f1a5c161',
    'J(111,3)': '67a24890f1a5c161',
    'J(112,3)': '67a24890f1a5c161',
    'J(113,3)': '67a24890f1a5c161',
    'J(114,3)': '67a24890f1a5c161',
    'J(115,3)': '67a24890f1a5c161',
    'J(116,3)': '67a24890f1a5c161',
    'J(117,3)': '67a24890f1a5c161',
    'J(118,3)': '67a24890f1a5c161',
    'J(119,3)': '67a24890f1a5c161',
    'J(120,3)': '67a24890f1a5c161',
    'J(121,3)': '67a24890f1a5c161',
    'J(122,3)': '67a24890f1a5c161',
    'J(123,3)': '67a24890f1a5c161',
    'J(124,3)': '67a24890f1a5c161',
    'J(125,3)': '67a24890f1a5c161',
    'J(126,3)': '67a24890f1a5c161',
    'J(127,3)': '67a24890f1a5c161',
    'J(128,3)': '67a24890f1a5c161',
    'J(129,3)': '67a24890f1a5c161',
    'J(130,3)': '67a24890f1a5c161',
    'J(131,3)': '67a24890f1a5c161',
    'J(132,3)': '67a24890f1a5c161',
    'J(133,3)': '67a24890f1a5c161',
    'J(134,3)': '67a24890f1a5c161',
    'J(135,3)': '67a24890f1a5c161',
    'J(136,3)': '67a24890f1a5c161',
    'J(137,3)': '67a24890f1a5c161',
    'J(138,3)': '67a24890f1a5c161',
    'J(139,3)': '67a24890f1a5c161',
    'J(140,3)': '67a24890f1a5c161',
    'J(141,3)': '67a24890f1a5c161',
    'J(142,3)': '67a24890f1a5c161',
    'J(143,3)': '67a24890f1a5c161',
    'J(144,3)': '67a24890f1a5c161',
    'J(145,3)': '67a24890f1a5c161',
    'J(146,3)': '67a24890f1a5c161',
    'J(147,3)': '67a24890f1a5c161',
    'J(148,3)': '67a24890f1a5c161',
    'J(149,3)': '67a24890f1a5c161',
    'J(150,3)': '67a24890f1a5c161',
    'J(151,3)': '67a24890f1a5c161',
    'J(152,3)': '67a24890f1a5c161',
    'J(153,3)': '67a24890f1a5c161',
    'J(154,3)': '67a24890f1a5c161',
    'J(155,3)': '67a24890f1a5c161',
    'J(156,3)': '67a24890f1a5c161',
    'J(157,3)': '67a24890f1a5c161',
    'J(158,3)': '67a24890f1a5c161',
    'J(159,3)': '67a24890f1a5c161',
    'J(160,3)': '67a24890f1a5c161',
    'J(161,3)': '67a24890f1a5c161',
    'J(162,3)': '67a24890f1a5c161',
    'J(163,3)': '67a24890f1a5c161',
    'J(164,3)': '67a24890f1a5c161',
    'J(165,3)': '67a24890f1a5c161',
    'J(166,3)': '67a24890f1a5c161',
    'J(167,3)': '67a24890f1a5c161',
    'J(168,3)': '67a24890f1a5c161',
    'J(169,3)': '67a24890f1a5c161',
    'J(170,3)': '67a24890f1a5c161',
    'J(171,3)': '67a24890f1a5c161',
    'J(172,3)': '67a24890f1a5c161',
    'J(173,3)': '67a24890f1a5c161',
    'J(174,3)': '67a24890f1a5c161',
    'J(175,3)': '67a24890f1a5c161',
    'J(176,3)': '67a24890f1a5c161',
    'J(177,3)': '67a24890f1a5c161',
    'J(178,3)': '67a24890f1a5c161',
    'J(179,3)': '67a24890f1a5c161',
    'J(180,3)': '67a24890f1a5c161',
    'J(181,3)': '67a24890f1a5c161',
    'J(182,3)': '67a24890f1a5c161',
    'J(183,3)': '67a24890f1a5c161',
    'J(184,3)': '67a24890f1a5c161',
    'J(185,3)': '67a24890f1a5c161',
    'J(186,3)': '67a24890f1a5c161',
    'J(187,3)': '67a24890f1a5c161',
    'J(188,3)': '67a24890f1a5c161',
    'J(189,3)': '67a24890f1a5c161',
    'J(190,3)': '67a24890f1a5c161',
    'J(191,3)': '67a24890f1a5c161',
    'J(192,3)': '67a24890f1a5c161',
    'J(193,3)': '67a24890f1a5c161',
    'J(194,3)': '67a24890f1a5c161',
    'J(195,3)': '67a24890f1a5c161',
    'J(256,3)': '67a24890f1a5c161',
    'J(515,3)': '67a24890f1a5c161',
    'J(n,3) for all n >= 7': '873d3263ec378ba2',
}


def verify_ledger_csv(csv_path: Path, primary_metrics: dict, recursive_metrics: dict):
    """Strictly validate data/dead_end_ledger.csv and bind every row to recomputed metrics."""
    _require(csv_path.is_file(), f"{csv_path}: missing CSV ledger")
    raw = csv_path.read_bytes().decode("utf-8")
    for bad_ch in _FORBIDDEN_LINE_CHARS:
        _require(bad_ch not in raw, f"{csv_path.name}: forbidden control or line-separator character {bad_ch!r} rejected")
    _require(raw.strip() != "", f"{csv_path.name}: empty CSV file")

    try:
        rows = list(csv.reader(io.StringIO(raw, newline=""), strict=True))
    except csv.Error as exc:
        raise ValueError(f"{csv_path.name}: strict CSV parse error: {exc}") from exc
    for r_idx, row in enumerate(rows):
        for c_idx, cell in enumerate(row):
            _require("\n" not in cell and "\r" not in cell, f"{csv_path.name}: embedded newline in row {r_idx} col {c_idx}")
    _require(len(rows) >= 2, f"{csv_path.name}: missing header or data rows")
    header = rows[0]
    _require(len(set(header)) == len(header), f"{csv_path.name}: duplicate header columns {header}")
    _require(
        header == EXPECTED_LEDGER_HEADER,
        f"{csv_path.name}: header mismatch got={header}, expected={EXPECTED_LEDGER_HEADER}",
    )

    data_rows = rows[1:]
    expected_row_count = len(LEDGER_NUMERIC_ORDERS) + 1
    _require(
        len(data_rows) == expected_row_count,
        f"{csv_path.name}: expected {expected_row_count} data rows, got {len(data_rows)}",
    )

    seen_graphs = set()
    for idx, row in enumerate(data_rows):
        _require(
            len(row) == len(EXPECTED_LEDGER_HEADER),
            f"{csv_path.name}: row {idx + 1} expected {len(EXPECTED_LEDGER_HEADER)} columns, got {len(row)}",
        )
        graph = _require_nonempty_clean_str(row[0], f"{csv_path.name}:row[{idx + 1}].graph")
        _require(graph not in seen_graphs, f"{csv_path.name}: duplicate graph row {graph!r}")
        seen_graphs.add(graph)

        param = _require_nonempty_clean_str(row[1], f"{csv_path.name}:row[{idx + 1}].parameter")
        _require(param == "edge and mixed", f"{csv_path.name}: row {idx + 1} bad parameter {param!r}")
        prior_ev = _require_nonempty_clean_str(row[2], f"{csv_path.name}:row[{idx + 1}].prior_evidence")
        witness = _require_nonempty_clean_str(row[6], f"{csv_path.name}:row[{idx + 1}].witness")
        notes = _require_nonempty_clean_str(row[7], f"{csv_path.name}:row[{idx + 1}].search_notes")
        exp_ph = EXPECTED_LEDGER_PROSE_HASHES.get(graph)
        got_ph = hashlib.sha256(f"{prior_ev}\x1f{notes}".encode("utf-8")).hexdigest()[:16]
        _require(exp_ph is not None and got_ph == exp_ph, f"{csv_path.name}: row {idx + 1} ({graph}) prior_evidence/search_notes mismatch")
        rec_chk = _require_nonempty_clean_str(row[8], f"{csv_path.name}:row[{idx + 1}].recursive_check")
        source = _require_nonempty_clean_str(row[9], f"{csv_path.name}:row[{idx + 1}].source")
        _require(source == EXPECTED_LEDGER_SOURCE, f"{csv_path.name}: row {idx + 1} unexpected source {source!r}")

        if idx < len(LEDGER_NUMERIC_ORDERS):
            n = LEDGER_NUMERIC_ORDERS[idx]
            _require(
                graph == f"J({n},3)",
                f"{csv_path.name}: row {idx + 1} expected graph J({n},3), got {graph!r}",
            )
            exact_val = _parse_canon_nonneg_int(row[3], f"{csv_path.name}:row[{idx + 1}].exact_result")
            if n in PRIMARY_SET:
                pm = primary_metrics[n]
                _require(
                    exact_val == pm["b"],
                    f"{csv_path.name}: J({n},3) exact_result={exact_val} != verified b={pm['b']}",
                )
                if n >= 7:
                    _require(
                        exact_val == recursive_metrics[n]["b"],
                        f"{csv_path.name}: J({n},3) exact_result disagrees with recursive b",
                    )
                bfs_edges = _parse_canon_nonneg_int(row[4], f"{csv_path.name}:row[{idx + 1}].direct_BFS_edges")
                mixed_uniq = _parse_canon_nonneg_int(row[5], f"{csv_path.name}:row[{idx + 1}].direct_mixed_unique")
                _require(
                    bfs_edges == pm["E"],
                    f"{csv_path.name}: J({n},3) direct_BFS_edges={bfs_edges} != verified E={pm['E']}",
                )
                _require(
                    mixed_uniq == pm["mixed_unique"],
                    f"{csv_path.name}: J({n},3) direct_mixed_unique={mixed_uniq} != verified {pm['mixed_unique']}",
                )
                _require(
                    witness == f"witnesses/J{n}.txt",
                    f"{csv_path.name}: J({n},3) witness mismatch {witness!r}",
                )
                expected_rc = "exception" if n == 6 else "PASS supports"
                _require(
                    rec_chk == expected_rc,
                    f"{csv_path.name}: J({n},3) recursive_check={rec_chk!r} != {expected_rc!r}",
                )
                if n >= 7:
                    _require(pm["admissible"], f"{csv_path.name}: J({n},3) marked PASS supports but not admissible")
            else:
                rm = recursive_metrics[n]
                _require(
                    exact_val == rm["b"],
                    f"{csv_path.name}: J({n},3) exact_result={exact_val} != recursive b={rm['b']}",
                )
                _require(row[4] == "", f"{csv_path.name}: J({n},3) expected empty direct_BFS_edges, got {row[4]!r}")
                _require(row[5] == "", f"{csv_path.name}: J({n},3) expected empty direct_mixed_unique, got {row[5]!r}")
                _require(
                    witness == f"recursive(n={n}) via verification/verify_all.py",
                    f"{csv_path.name}: J({n},3) witness mismatch {witness!r}",
                )
                _require(
                    rec_chk == "PASS supports",
                    f"{csv_path.name}: J({n},3) expected PASS supports, got {rec_chk!r}",
                )
                _require(rm["admissible"], f"{csv_path.name}: J({n},3) not admissible")
        else:
            _require(
                graph == "J(n,3) for all n >= 7",
                f"{csv_path.name}: summary row graph mismatch {graph!r}",
            )
            exact_formula = _require_nonempty_clean_str(row[3], f"{csv_path.name}:summary.exact_result")
            _require(
                exact_formula == "floor(n(n-1)/4)",
                f"{csv_path.name}: summary formula mismatch {exact_formula!r}",
            )
            _require(row[4] == "" and row[5] == "", f"{csv_path.name}: summary numeric cells must be empty")
            _require(witness == "verification/verify_all.py", f"{csv_path.name}: summary witness mismatch {witness!r}")
            _require(notes == "paper/PROOF.md", f"{csv_path.name}: summary notes mismatch {notes!r}")
            _require(rec_chk == "strong induction", f"{csv_path.name}: summary recursive_check mismatch {rec_chk!r}")

    return len(data_rows)


def _expect_raises(fn, label: str):
    try:
        fn()
    except ValueError as exc:
        return str(exc)
    raise ValueError(f"Negative control {label} unexpectedly PASSED without raising ValueError")


def run_negative_controls(
    repo_root: Path = REPO_ROOT,
    primary_metrics: dict | None = None,
    recursive_metrics: dict | None = None,
):
    """Run comprehensive -O-safe negative controls covering math, JSON, witnesses, and CSV."""
    witness_dir = repo_root / "witnesses"
    zenodo_path = repo_root / ".zenodo.json"
    csv_path = repo_root / "data" / "dead_end_ledger.csv"

    _, _, _, j6 = load_witness(witness_dir / "J6.txt")
    _, _, _, j7 = load_witness(witness_dir / "J7.txt")
    _, _, _, j8 = load_witness(witness_dir / "J8.txt")
    _, _, _, j9 = load_witness(witness_dir / "J9.txt")
    _, _, _, j10 = load_witness(witness_dir / "J10.txt")

    results = []

    # --- Mathematical negative controls (NC01-NC12) ---
    c1 = j6[:-1]
    bfs1 = true_graph_bfs_mixed(6, c1)
    sup1 = analyze_supports(6, c1)
    _require(bfs1["ee_coll"] > 0 and not sup1["distinct_supports"], "NC01 failed to reject")
    results.append(("NC01_drop_J6_b7", f"REJECTED (ee_coll={bfs1['ee_coll']}, distinct={sup1['distinct_supports']})"))

    c2 = j7[:-1]
    bfs2 = true_graph_bfs_mixed(7, c2)
    sup2 = analyze_supports(7, c2)
    _require(bfs2["ee_coll"] > 0 and not sup2["admissible"], "NC02 failed to reject")
    results.append(("NC02_drop_J7_b9", f"REJECTED (ee_coll={bfs2['ee_coll']}, m0={sup2['mult_counts'].get(0, 0)})"))

    c3 = j8[:-1]
    bfs3 = true_graph_bfs_mixed(8, c3)
    sup3 = analyze_supports(8, c3)
    _require(bfs3["ee_coll"] > 0 and not sup3["admissible"], "NC03 failed to reject")
    results.append(("NC03_drop_J8_b13", f"REJECTED (ee_coll={bfs3['ee_coll']}, adm={sup3['admissible']})"))

    c4 = j10[:-1]
    bfs4 = true_graph_bfs_mixed(10, c4)
    sup4 = analyze_supports(10, c4)
    _require(bfs4["ee_coll"] > 0 and not sup4["admissible"], "NC04 failed to reject")
    results.append(("NC04_drop_J10_b21", f"REJECTED (ee_coll={bfs4['ee_coll']}, adm={sup4['admissible']})"))

    _require((0, 1, 3) in j9 and (0, 1, 2) not in j9, "NC05 precondition failed")
    c5 = [(0, 1, 2) if t == (0, 1, 3) else t for t in j9]
    bfs5 = true_graph_bfs_mixed(9, c5)
    _require(bfs5["ee_coll"] > 0, "NC05 failed to reject")
    results.append(("NC05_swap_J9_013_to_012", f"REJECTED (ee_coll={bfs5['ee_coll']}, sample={bfs5['sample_ee']})"))

    _require((0, 1, 9) in j10 and (0, 2, 3) not in j10, "NC06 precondition failed")
    c6 = [(0, 2, 3) if t == (0, 1, 9) else t for t in j10]
    bfs6 = true_graph_bfs_mixed(10, c6)
    sup6 = analyze_supports(10, c6)
    _require(bfs6["ee_coll"] > 0 and sup6["mult_counts"].get(0, 0) >= 2, "NC06 failed to reject")
    results.append(("NC06_two_empty_pairs_J10", f"REJECTED (ee_coll={bfs6['ee_coll']}, m0={sup6['mult_counts'].get(0, 0)})"))

    c7 = j10[:-1] + [j10[0]]
    ok7, msg7 = validate_format(10, 3, 22, c7)
    bfs7 = true_graph_bfs_mixed(10, c7)
    _require((not ok7) and bfs7["ee_coll"] > 0, "NC07 failed to reject")
    results.append(("NC07_duplicate_landmark_J10", f"REJECTED (fmt='{msg7}', ee_coll={bfs7['ee_coll']})"))

    c8 = j10[:-1] + [(0, 1, 10)]
    ok8, msg8 = validate_format(10, 3, 22, c8)
    _require(not ok8, "NC08 failed to reject")
    results.append(("NC08_out_of_range_J10", f"REJECTED (fmt='{msg8}')"))

    c9 = [(0, 0, 1)] + j7[1:]
    ok9, msg9 = validate_format(7, 3, 10, c9)
    _require(not ok9, "NC09 failed to reject")
    results.append(("NC09_repeated_coord_J7", f"REJECTED (fmt='{msg9}')"))

    c10 = [(0, 1, 2), (0, 1, 3), (0, 2, 3)]
    bfs10 = true_graph_bfs_mixed(4, c10)
    _require(bfs10["vv_coll"] == 0 and bfs10["ee_coll"] == 0 and bfs10["ve_coll"] == 3, "NC10 failed to reject")
    results.append(("NC10_ve_collision_J4", f"REJECTED mixed (vv=0, ee=0, ve_coll={bfs10['ve_coll']})"))

    c11 = list(combinations(range(5), 3))[:8]
    bfs11 = true_graph_bfs_mixed(6, c11)
    _require(bfs11["ee_coll"] > 0 and bfs11["ve_coll"] > 0, "NC11 failed to reject")
    results.append(("NC11_avoid_point5_J6", f"REJECTED (ee_coll={bfs11['ee_coll']}, ve_coll={bfs11['ve_coll']})"))

    _require((0, 1, 4) in j8 and (0, 4, 5) not in j8, "NC12 precondition failed")
    c12 = [(0, 4, 5) if t == (0, 1, 4) else t for t in j8]
    bfs12 = true_graph_bfs_mixed(8, c12)
    sup12 = analyze_supports(8, c12)
    _require(
        bfs12["vv_coll"] == 0 and bfs12["ee_coll"] == 0 and bfs12["ve_coll"] == 0,
        "NC12 basis check failed",
    )
    _require(
        sup12["distinct_supports"] and max(sup12["mult_counts"]) == 2
        and sup12["mult_counts"].get(0, 0) == 1 and not sup12["admissible"],
        "NC12 failed to catch admissibility trap",
    )
    results.append((
        "NC12_even_M_admissibility_trap_J8",
        f"REJECTED admissibility (valid basis, distinct=True, m0=1, adm={sup12['admissible']})",
    ))

    # --- Strict JSON parser & closed schema controls (NC13-NC24) ---
    _expect_raises(lambda: loads_json_strict('{"x": NaN}'), "NC13_json_nan")
    results.append(("NC13_json_nan", "REJECTED (NaN)"))

    _expect_raises(lambda: loads_json_strict('{"x": Infinity}'), "NC14_json_inf")
    _expect_raises(lambda: loads_json_strict('{"x": -Infinity}'), "NC14_json_neg_inf")
    results.append(("NC14_json_infinity", "REJECTED (Infinity/-Infinity)"))

    _expect_raises(lambda: loads_json_strict('{"x": 1e999}'), "NC15_json_overflow_pos")
    _expect_raises(lambda: loads_json_strict('{"x": -1e999}'), "NC15_json_overflow_neg")
    results.append(("NC15_json_float_overflow", "REJECTED (1e999/-1e999)"))

    _expect_raises(lambda: loads_json_strict('{"x": 1e-400}'), "NC16_json_underflow")
    results.append(("NC16_json_float_underflow", "REJECTED (1e-400)"))

    _expect_raises(lambda: loads_json_strict('{"x": -0.0}'), "NC17_json_neg_zero_float")
    _expect_raises(lambda: loads_json_strict('{"x": -0}'), "NC17_json_neg_zero_int")
    results.append(("NC17_json_signed_zero", "REJECTED (-0.0/-0)"))

    _expect_raises(lambda: loads_json_strict('{"a": 1, "a": 2}'), "NC18_json_dup_key")
    _expect_raises(lambda: loads_json_strict('{"a": {"k": 1, "k": 2}}'), "NC18_json_nested_dup_key")
    results.append(("NC18_json_duplicate_keys", "REJECTED (top-level & nested)"))

    _expect_raises(lambda: dumps_json_strict({"x": float("nan")}), "NC19_dumps_nan")
    _expect_raises(lambda: dumps_json_strict({"x": float("inf")}), "NC19_dumps_inf")
    results.append(("NC19_json_dumps_allow_nan_false", "REJECTED (NaN/Inf serialization)"))

    base_zenodo = load_json_strict(zenodo_path)
    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)

        z_extra = dict(base_zenodo)
        z_extra["unexpected_field"] = "bad"
        p_extra = tmp / "z_extra.json"
        p_extra.write_text(dumps_json_strict(z_extra), encoding="utf-8")
        _expect_raises(lambda: verify_zenodo_metadata(p_extra), "NC20_zenodo_extra_key")
        results.append(("NC20_zenodo_extra_key", "REJECTED (closed schema)"))

        z_miss = dict(base_zenodo)
        del z_miss["version"]
        p_miss = tmp / "z_miss.json"
        p_miss.write_text(dumps_json_strict(z_miss), encoding="utf-8")
        _expect_raises(lambda: verify_zenodo_metadata(p_miss), "NC21_zenodo_missing_key")
        results.append(("NC21_zenodo_missing_key", "REJECTED (missing required key)"))

        z_bool = dict(base_zenodo)
        z_bool["version"] = True
        p_bool = tmp / "z_bool.json"
        p_bool.write_text(dumps_json_strict(z_bool), encoding="utf-8")
        _expect_raises(lambda: verify_zenodo_metadata(p_bool), "NC22_zenodo_bool_injection")
        results.append(("NC22_zenodo_bool_injection", "REJECTED (bool type injection)"))

        z_orcid = dict(base_zenodo)
        z_orcid["creators"] = [dict(base_zenodo["creators"][0], orcid="0000-0000-0000-0000")]
        p_orcid = tmp / "z_orcid.json"
        p_orcid.write_text(dumps_json_strict(z_orcid), encoding="utf-8")
        _expect_raises(lambda: verify_zenodo_metadata(p_orcid), "NC23_zenodo_bad_orcid")
        results.append(("NC23_zenodo_bad_orcid", "REJECTED (ORCID mismatch)"))

        ok_bool_n, _ = validate_format(True, 3, 1, [(0, 1, 2)])
        ok_float_c, _ = validate_format(7, 3, 10, [(0, 1, 2.0)] + j7[1:])
        ok_bool_c, _ = validate_format(7, 3, 10, [(False, True, 2)] + j7[1:])
        _require((not ok_bool_n) and (not ok_float_c) and (not ok_bool_c), "NC24 failed to reject bool/float")
        results.append(("NC24_bool_float_injection", "REJECTED (strict int check)"))

        # --- Strict witness text parser controls (NC25-NC29) ---
        _expect_raises(lambda: parse_witness_text("6 3 1\n0 1 NaN\n", "nc25a"), "NC25_witness_nan")
        _expect_raises(lambda: parse_witness_text("6 3 1\n0 1 2.0\n", "nc25b"), "NC25_witness_float")
        results.append(("NC25_witness_nan_float", "REJECTED (non-canonical token)"))

        _expect_raises(lambda: parse_witness_text("6 3 1\n-0 1 2\n", "nc26a"), "NC26_witness_neg_zero")
        _expect_raises(lambda: parse_witness_text("6 3 1\n01 2 3\n", "nc26b"), "NC26_witness_leading_zero")
        _expect_raises(lambda: parse_witness_text("6 3 1\n\n0 1 2\n", "nc26c"), "NC26_witness_blank_line")
        results.append(("NC26_witness_signed_zero_or_blank", "REJECTED (-0/01/blank)"))

        _expect_raises(lambda: parse_witness_text("6 3 1\n0 1 2 3\n", "nc27a"), "NC27_witness_extra_col")
        ok_b_mis, _ = validate_format(6, 3, 9, j6)
        _require(not ok_b_mis, "NC27 header b mismatch failed to reject")
        results.append(("NC27_witness_width_and_b_mismatch", "REJECTED (column/row mismatch)"))

        ok_unsorted, _ = validate_format(7, 3, 10, [(1, 0, 2)] + j7[1:])
        _require(not ok_unsorted, "NC28 unsorted triple failed to reject")
        results.append(("NC28_witness_unsorted_triple", "REJECTED (unsorted triple)"))

        # Compensating witness edit: drop 1 row AND decrement header b from 22 -> 21
        comp_j10 = j10[:-1]
        ok_comp_fmt, _ = validate_format(10, 3, 21, comp_j10)
        _require(ok_comp_fmt, "NC29 setup should be syntactically valid with b=21")
        comp_ok, _, _, _ = exact_mixed_verify(10, comp_j10)
        comp_sup = analyze_supports(10, comp_j10)
        _require((not comp_ok) and (not comp_sup["admissible"]), "NC29 compensating drop failed to reject")
        results.append(("NC29_compensating_header_row_drop", "REJECTED (mixed + admissibility)"))

        # --- Strict CSV ledger controls (NC30-NC36) ---
        if primary_metrics is not None and recursive_metrics is not None:
            raw_csv_lines = csv_path.read_bytes().decode("utf-8").rstrip("\n").split("\n")

            def _check_mutated_csv(lines, label):
                mut_path = tmp / f"{label}.csv"
                mut_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
                _expect_raises(
                    lambda: verify_ledger_csv(mut_path, primary_metrics, recursive_metrics),
                    label,
                )

            # NC30: duplicate header column
            bad_hdr = raw_csv_lines[0].replace("source", "graph")
            _check_mutated_csv([bad_hdr] + raw_csv_lines[1:], "NC30_csv_dup_header")
            results.append(("NC30_csv_duplicate_header", "REJECTED (duplicate/renamed header)"))

            # NC31: missing row & extra duplicate row
            _check_mutated_csv(raw_csv_lines[:-1], "NC31_csv_missing_row")
            _check_mutated_csv(raw_csv_lines + [raw_csv_lines[1]], "NC31_csv_extra_row")
            results.append(("NC31_csv_missing_or_extra_row", "REJECTED (row inventory mismatch)"))

            # NC32: swapped rows (J7 and J8)
            swapped = list(raw_csv_lines)
            swapped[2], swapped[3] = swapped[3], swapped[2]
            _check_mutated_csv(swapped, "NC32_csv_swapped_rows")
            results.append(("NC32_csv_swapped_rows", "REJECTED (row ordering mismatch)"))

            # NC33: NaN / Infinity / bool injected into CSV
            nan_lines = list(raw_csv_lines)
            nan_lines[2] = nan_lines[2].replace(",10,210,", ",NaN,210,", 1)
            _check_mutated_csv(nan_lines, "NC33_csv_nan")
            bool_lines = list(raw_csv_lines)
            bool_lines[2] = bool_lines[2].replace(",period 5,", ",true,", 1)
            _check_mutated_csv(bool_lines, "NC33_csv_bool")
            results.append(("NC33_csv_nan_and_bool_injection", "REJECTED (NaN/bool injection)"))

            # NC34: corrupted exact_result
            bad_exact = list(raw_csv_lines)
            bad_exact[5] = bad_exact[5].replace(",22,1260,1380,", ",21,1260,1380,", 1)
            _check_mutated_csv(bad_exact, "NC34_csv_bad_exact_result")
            results.append(("NC34_csv_corrupted_exact_result", "REJECTED (bound witness mismatch)"))

            # NC35: compensating edit on direct_BFS_edges (+10) AND direct_mixed_unique (+10)
            comp_csv = list(raw_csv_lines)
            comp_csv[5] = comp_csv[5].replace(",22,1260,1380,", ",22,1270,1390,", 1)
            _check_mutated_csv(comp_csv, "NC35_csv_compensating_counts")
            results.append(("NC35_csv_compensating_counts", "REJECTED (independent E and V+E binding)"))

            # NC36: corrupted summary row formula
            bad_sum = list(raw_csv_lines)
            bad_sum[-1] = bad_sum[-1].replace("floor(n(n-1)/4)", "floor(n(n-1)/3)")
            _check_mutated_csv(bad_sum, "NC36_csv_bad_summary_formula")
            results.append(("NC36_csv_corrupted_summary_formula", "REJECTED (summary row mismatch)"))

    return results


def run_selftest(repo_root: Path = REPO_ROOT):
    """Pre-validate ALL shipped artifacts cleanly, then run all -O-safe negative controls."""
    t0 = time.time()
    print("=== SELFTEST Step 1: Complete Baseline Validation of Shipped Artifacts ===")
    verify_zenodo_metadata(repo_root / ".zenodo.json")
    print("  PASS .zenodo.json strict JSON & closed schema.")
    primary_metrics = verify_primary_witnesses(repo_root / "witnesses", verbose=False)
    print(f"  PASS All {len(primary_metrics)}/{len(PRIMARY_ORDERS)} primary witnesses verified.")
    recursive_metrics = verify_recursive_construction(repo_root / "witnesses", verbose=False)
    print(f"  PASS Recursive construction & {len(recursive_metrics)} replay orders verified.")
    verify_relaxation10(repo_root / "witnesses")
    print("  PASS relaxation10.txt verified.")
    ledger_rows = verify_ledger_csv(
        repo_root / "data" / "dead_end_ledger.csv",
        primary_metrics,
        recursive_metrics,
    )
    print(f"  PASS data/dead_end_ledger.csv ({ledger_rows} rows) verified and bound.")

    print("\n=== SELFTEST Step 2: Hostile Negative Controls (-O-Safe) ===")
    nc_results = run_negative_controls(
        repo_root=repo_root,
        primary_metrics=primary_metrics,
        recursive_metrics=recursive_metrics,
    )
    for name, status in nc_results:
        print(f"  PASS {name}: {status}")

    elapsed = time.time() - t0
    print(f"\nSELFTEST PASSED ({len(nc_results)} negative controls + full baseline) in {elapsed:.2f}s.")


def run_full_verification(repo_root: Path = REPO_ROOT):
    t0 = time.time()
    print("=== 0. Metadata Verification (.zenodo.json) ===")
    zdata = verify_zenodo_metadata(repo_root / ".zenodo.json")
    print(f"  PASS .zenodo.json: version={zdata['version']}, license={zdata['license']}, orcid={zdata['creators'][0]['orcid']}")

    print("\n=== 1. Primary Witness Verification (34 files: J6..J67) ===")
    primary_metrics = verify_primary_witnesses(repo_root / "witnesses", verbose=True)
    print(f"All {len(primary_metrics)}/{len(PRIMARY_ORDERS)} primary witnesses PASSED.")

    print("\n=== 2. Recursive Construction, TD(5, m), Finite Coverage, and Tail ===")
    recursive_metrics = verify_recursive_construction(repo_root / "witnesses", verbose=True)

    print("\n=== 3. Exhaustive J(6, 3) Exclusion and Small-Order Boundary Checks ===")
    checked6, valid6 = verify_j6_exhaustive()
    print(f"  PASS Exhaustive J(6, 3): {checked6:,} 7-subsets checked, {valid6} have 15 distinct supports.")
    (e4, m4), (e5, m5) = verify_small_exact_j4_j5()
    print(f"  PASS Boundary checks: J(4, 3) edim={e4} != mdim={m4}; J(5, 3) edim={e5} == mdim={m5}.")

    print("\n=== 4. Corollary 2.4 Relaxation Check at J(10, 3) ===")
    c_ok, missing, bfs10 = verify_relaxation10(repo_root / "witnesses")
    print(
        f"  PASS relaxation10.txt: {c_ok}/360 Corollary 2.4 constraints satisfied, "
        f"{len(missing)} disjoint missing pairs {missing}, "
        f"{bfs10['e_unique']}/1,260 unique edges ({bfs10['ee_coll']} colliding edge pairs)."
    )

    print("\n=== 5. Ledger Verification (data/dead_end_ledger.csv) ===")
    ledger_rows = verify_ledger_csv(
        repo_root / "data" / "dead_end_ledger.csv",
        primary_metrics,
        recursive_metrics,
    )
    print(
        f"  PASS data/dead_end_ledger.csv: {ledger_rows} rows verified "
        f"(headers, inventory, types, and bound metrics)."
    )

    print("\n=== 6. Hostile Negative Controls (-O-Safe) ===")
    nc_results = run_negative_controls(
        repo_root=repo_root,
        primary_metrics=primary_metrics,
        recursive_metrics=recursive_metrics,
    )
    for name, status in nc_results:
        print(f"  PASS {name}: {status}")

    elapsed = time.time() - t0
    print(f"\nALL VERIFICATION CHECKS PASSED in {elapsed:.2f}s.")


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Clean-room verifier for J(n, 3) edge and mixed metric dimension."
    )
    parser.add_argument(
        "--selftest",
        action="store_true",
        help="Run complete baseline validation followed by -O-safe negative controls.",
    )
    parser.add_argument(
        "--repo-root",
        type=Path,
        default=REPO_ROOT,
        help="Repository root directory to verify (defaults to parent of verification/).",
    )
    args = parser.parse_args(argv)
    repo_root = args.repo_root.resolve()
    if args.selftest:
        run_selftest(repo_root)
    else:
        run_full_verification(repo_root)


if __name__ == "__main__":
    main()
