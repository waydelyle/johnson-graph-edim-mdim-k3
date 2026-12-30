"""Rebuild figures/diagnostic.png from serialized J(10, 3) witnesses using ImageMagick 7."""
import os
import subprocess
from collections import Counter
from itertools import combinations
from pathlib import Path

FIG_DIR = Path(__file__).resolve().parent
WITNESS_DIR = FIG_DIR.parent / "witnesses"

REGULAR_FONT = os.getenv("REGULAR_FONT", "/System/Library/Fonts/Supplemental/Arial.ttf")
BOLD_FONT = os.getenv("BOLD_FONT", "/System/Library/Fonts/Supplemental/Arial Bold.ttf")
INK = "#112c42"
SLATE = "#415e71"
PALETTE = ["#c34420", "#d9e9f0", "#106669"]

ops = []


def label(x, y, size, words, color=INK, heavy=False):
    font = BOLD_FONT if heavy else REGULAR_FONT
    ops.append(f"font '{font}' font-size {size} fill '{color}' text {x},{y} '{words}'")


def box(x, y, w, h, color):
    ops.append(f"fill '{color}' rectangle {x},{y} {x + w - 1},{y + h - 1}")


def measure(path: Path):
    rows = [set(map(int, line.split())) for line in path.read_text().splitlines()[1:]]
    pairs = Counter(pair for s in rows for pair in combinations(sorted(s), 2))
    verts = list(map(set, combinations(range(10), 3)))
    edge_codes = Counter(
        tuple(min(len(x - s), len(y - s)) for s in rows)
        for x, y in combinations(verts, 2)
        if len(x & y) == 2
    )
    vert_codes = Counter(tuple(len(x - s) for s in rows) for x in verts)
    mixed_unique = len(set(edge_codes.keys()) | set(vert_codes.keys()))
    edge_collisions = sum(t * (t - 1) // 2 for t in edge_codes.values())
    return pairs, len(edge_codes), edge_collisions, mixed_unique


def main():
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
        ("relaxation10.txt", "20 landmarks  /  Hitting set"),
        ("J10.txt", "22 landmarks  /  Mixed basis"),
    ]
    for side, (filename, title) in enumerate(panels):
        x = 124 + 1140 * side
        counts, edge_unique, collisions, mixed_unique = measure(WITNESS_DIR / filename)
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

    out_path = FIG_DIR / "diagnostic.png"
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
