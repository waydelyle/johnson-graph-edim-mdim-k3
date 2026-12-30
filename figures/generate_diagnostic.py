"""Rebuild figures/diagnostic.png from serialized J(10, 3) witnesses using ImageMagick 7."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations
import os
from pathlib import Path
import re
import subprocess

FIG_DIR = Path(__file__).resolve().parent
WITNESS_DIR = FIG_DIR.parent / "witnesses"

REGULAR_FONT = os.getenv("REGULAR_FONT", "/System/Library/Fonts/Supplemental/Arial.ttf")
BOLD_FONT = os.getenv("BOLD_FONT", "/System/Library/Fonts/Supplemental/Arial Bold.ttf")
INK = "#112c42"
SLATE = "#415e71"
PALETTE = ["#c34420", "#d9e9f0", "#106669"]

_CANON_INT_RE = re.compile(r"^(?:0|[1-9][0-9]*)$")


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def _parse_canon_nonneg_int(token: str, label: str) -> int:
    _require(type(token) is str, f"{label}: expected str token")
    _require(
        _CANON_INT_RE.fullmatch(token) is not None,
        f"{label}: non-canonical integer token {token!r}",
    )
    val = int(token)
    _require(type(val) is int, f"{label}: parsed value is not int")
    return val


_FORBIDDEN_LINE_CHARS = ("\x00", "\r", "\x0b", "\x0c", "\x85", "\u2028", "\u2029")


def load_witness_strict(path: Path, expected_n: int, expected_b: int):
    _require(path.is_file(), f"{path}: missing witness file")
    raw = path.read_bytes().decode("utf-8")
    for bad_ch in _FORBIDDEN_LINE_CHARS:
        _require(bad_ch not in raw, f"{path.name}: forbidden control or line-separator character {bad_ch!r} rejected")
    _require(raw != "", f"{path.name}: empty witness file")

    lines = raw[:-1].split("\n") if raw.endswith("\n") else raw.split("\n")
    _require(len(lines) == expected_b + 1, f"{path.name}: expected {expected_b + 1} lines, got {len(lines)}")

    header_parts = lines[0].split(" ")
    _require(len(header_parts) == 3, f"{path.name}: malformed header {lines[0]!r}")
    n = _parse_canon_nonneg_int(header_parts[0], f"{path.name}:header.n")
    k = _parse_canon_nonneg_int(header_parts[1], f"{path.name}:header.k")
    b = _parse_canon_nonneg_int(header_parts[2], f"{path.name}:header.b")
    _require(
        (n, k, b) == (expected_n, 3, expected_b),
        f"{path.name}: header mismatch got {(n, k, b)}, expected {(expected_n, 3, expected_b)}",
    )

    triples = []
    seen = set()
    for idx, line in enumerate(lines[1:]):
        _require(line != "", f"{path.name}: blank line at row {idx}")
        parts = line.split(" ")
        _require(len(parts) == 3, f"{path.name}: row {idx} expected 3 space-separated tokens")
        a = _parse_canon_nonneg_int(parts[0], f"{path.name}:row[{idx}][0]")
        b_pt = _parse_canon_nonneg_int(parts[1], f"{path.name}:row[{idx}][1]")
        c = _parse_canon_nonneg_int(parts[2], f"{path.name}:row[{idx}][2]")
        _require(
            0 <= a < b_pt < c < expected_n,
            f"{path.name}: row {idx} invalid sorted triple {(a, b_pt, c)} for n={expected_n}",
        )
        t = (a, b_pt, c)
        _require(t not in seen, f"{path.name}: row {idx} duplicate triple {t}")
        seen.add(t)
        triples.append(t)
    return n, k, b, triples


def measure(path: Path, expected_b: int, expect_mixed_basis: bool):
    n, _, _, triples = load_witness_strict(path, expected_n=10, expected_b=expected_b)
    rows = [frozenset(t) for t in triples]

    pair_to_idx = defaultdict(list)
    for idx, (a, b_pt, c) in enumerate(triples):
        pair_to_idx[(a, b_pt)].append(idx)
        pair_to_idx[(a, c)].append(idx)
        pair_to_idx[(b_pt, c)].append(idx)

    pairs = Counter()
    supports = set()
    missing_pairs = []
    single_pairs = set()
    for p in combinations(range(n), 2):
        sup = tuple(pair_to_idx[p])
        mult = len(sup)
        _require(mult in (0, 1, 2), f"{path.name}: pair {p} multiplicity {mult} outside {{0, 1, 2}}")
        if mult > 0:
            pairs[p] = mult
        else:
            missing_pairs.append(p)
        if mult == 1:
            single_pairs.add(p)
        supports.add(sup)

    verts = [frozenset(v) for v in combinations(range(n), 3)]
    _require(len(verts) == 120, f"{path.name}: unexpected vertex count {len(verts)}")

    edge_codes = Counter(
        tuple(min(len(x - s), len(y - s)) for s in rows)
        for x, y in combinations(verts, 2)
        if len(x & y) == 2
    )
    _require(sum(edge_codes.values()) == 1260, f"{path.name}: unexpected edge count")
    vert_codes = Counter(tuple(len(x - s) for s in rows) for x in verts)

    vv_collisions = sum(t * (t - 1) // 2 for t in vert_codes.values())
    edge_collisions = sum(t * (t - 1) // 2 for t in edge_codes.values())
    ve_collisions = sum(vert_codes[sig] * edge_codes[sig] for sig in vert_codes if sig in edge_codes)
    mixed_unique = len(set(edge_codes.keys()) | set(vert_codes.keys()))

    if expect_mixed_basis:
        _require(len(supports) == 45, f"{path.name}: pair supports are not pairwise distinct")
        _require(len(missing_pairs) == 1, f"{path.name}: expected 1 missing pair, got {len(missing_pairs)}")
        _require(len(single_pairs) == 22, f"{path.name}: expected 22 single-occurrence pairs")
        _require(
            all(sum((p in single_pairs) for p in combinations(t, 2)) == 1 for t in triples),
            f"{path.name}: admissibility single-pair condition failed",
        )
        _require(
            vv_collisions == 0 and edge_collisions == 0 and ve_collisions == 0,
            f"{path.name}: mixed basis has collisions (vv={vv_collisions}, ee={edge_collisions}, ve={ve_collisions})",
        )
        _require(
            len(edge_codes) == 1260 and mixed_unique == 1380,
            f"{path.name}: expected 1260 unique edges and 1380 mixed unique, got ({len(edge_codes)}, {mixed_unique})",
        )
    else:
        constraints_ok = 0
        for z in range(n):
            others = [x for x in range(n) if x != z]
            for a, b_pt in combinations(others, 2):
                if any((z in s) and ((a in s) != (b_pt in s)) for s in rows):
                    constraints_ok += 1
        _require(constraints_ok == 360, f"{path.name}: expected 360 Corollary 2.4 constraints, got {constraints_ok}")
        _require(len(missing_pairs) == 5, f"{path.name}: expected 5 missing pairs, got {len(missing_pairs)}")
        flat_missing = [x for p in missing_pairs for x in p]
        _require(len(set(flat_missing)) == 10, f"{path.name}: missing pairs are not pairwise disjoint")
        _require(
            vv_collisions == 0 and ve_collisions == 0 and edge_collisions == 10,
            f"{path.name}: expected (vv=0, ee=10, ve=0), got ({vv_collisions}, {edge_collisions}, {ve_collisions})",
        )
        _require(
            len(edge_codes) == 1250 and mixed_unique == 1370,
            f"{path.name}: expected 1250 unique edges and 1370 mixed unique, got ({len(edge_codes)}, {mixed_unique})",
        )

    return pairs, len(edge_codes), edge_collisions, mixed_unique


def build_draw_ops(witness_dir: Path) -> list[str]:
    ops = []

    def label(x, y, size, words, color=INK, heavy=False):
        font = BOLD_FONT if heavy else REGULAR_FONT
        ops.append(f"font '{font}' font-size {size} fill '{color}' text {x},{y} '{words}'")

    def box(x, y, w, h, color):
        ops.append(f"fill '{color}' rectangle {x},{y} {x + w - 1},{y + h - 1}")

    label(100, 92, 38, "JOHNSON GRAPH    /    J(10, 3)", SLATE, True)
    label(96, 197, 80, "Which point pairs do the landmarks cover?", INK, True)
    label(
        100,
        268,
        41,
        "Each cell counts the landmark triples containing both points. Each unordered pair appears twice.",
        SLATE,
    )
    box(100, 320, 2200, 3, "#d2dfe4")

    panels = [
        ("relaxation10.txt", "20 landmarks  /  Hitting set", 20, False),
        ("J10.txt", "22 landmarks  /  Mixed basis", 22, True),
    ]
    for side, (filename, title, expected_b, expect_mixed_basis) in enumerate(panels):
        x = 124 + 1140 * side
        counts, edge_unique, collisions, mixed_unique = measure(
            witness_dir / filename,
            expected_b=expected_b,
            expect_mixed_basis=expect_mixed_basis,
        )
        label(x, 410, 54, title, INK, True)
        missing_count = 45 - len(counts)
        missing_text = f"{missing_count} missing pairs" if missing_count != 1 else "1 missing pair"
        label(x, 476, 40, missing_text, PALETTE[0] if not side else PALETTE[2], True)
        for i in range(10):
            label(x + 138 + 86 * i, 556, 35, str(i), SLATE, True)
            label(x + 46, 618 + 86 * i, 35, str(i), SLATE, True)
            for j in range(10):
                if i == j:
                    continue
                c = counts[tuple(sorted((i, j)))]
                _require(c in (0, 1, 2), f"{filename}: invalid pair coverage count {c}")
                box(x + 108 + 86 * j, 565 + 86 * i, 81, 81, PALETTE[c])
                label(x + 138 + 86 * j, 619 + 86 * i, 36, str(c), "white" if c != 1 else INK, True)
        label(x, 1510, 48, f"{edge_unique:,} of 1,260 distinct edge signatures", INK, True)
        if collisions:
            sub = f"{collisions:,} indistinguishable edge pairs"
        else:
            sub = f"All {mixed_unique:,} vertex and edge signatures are mutually distinct."
        label(x, 1578, 38, sub, SLATE)

    box(100, 1645, 2200, 3, "#d2dfe4")
    label(
        100,
        1728,
        40,
        "The hitting condition allows disjoint missing pairs. Edge resolution allows at most one missing pair.",
        INK,
    )
    return ops


def main(argv=None):
    parser = argparse.ArgumentParser(
        description="Rebuild figures/diagnostic.png from verified J(10, 3) witnesses."
    )
    parser.add_argument(
        "--witness-dir",
        type=Path,
        default=WITNESS_DIR,
        help="Directory containing relaxation10.txt and J10.txt.",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=FIG_DIR / "diagnostic.png",
        help="Output PNG path.",
    )
    args = parser.parse_args(argv)

    ops = build_draw_ops(args.witness_dir.resolve())
    out_path = args.output.resolve()
    subprocess.run(
        [
            "magick",
            "-size",
            "2400x1800",
            "xc:white",
            "-units",
            "PixelsPerInch",
            "-draw",
            "\n".join(ops),
            "-density",
            "300",
            "-depth",
            "8",
            f"PNG24:{out_path}",
        ],
        check=True,
    )
    print(f"Wrote {out_path} ({out_path.stat().st_size:,} bytes)")


if __name__ == "__main__":
    main()
