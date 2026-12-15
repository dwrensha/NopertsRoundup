"""Reproduce the README tree counts from the Lean certificate plans."""

from collections import Counter
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def strings(path):
    return re.findall(r'"([^"]*)"', (ROOT / path).read_text())


def count(trees, batches=None):
    """Read preorder trees, expanding worker references at the current depth."""
    leaves = Counter()
    max_depth = 0

    def visit(tokens, depth):
        nonlocal max_depth
        token = next(tokens)
        if token.startswith("S"):
            visit(tokens, depth + 1)
            visit(tokens, depth + 1)
        elif batches and token.startswith("W"):
            # For RID and deltoidal there are no batches and W denotes a leaf.
            visit(batches[int(token[1:])], depth)
        else:
            max_depth = max(max_depth, depth)
            leaves[token[0]] += 1

    for tree in trees:
        tokens = iter(tree)
        visit(tokens, 0)
        if next(tokens, None) is not None:
            raise ValueError("trailing tokens in tree")
    if batches and any(next(b, None) is not None for b in batches.values()):
        raise ValueError("trailing tokens in batch")
    return sum(leaves.values()), max_depth, leaves


def chart_leaves(paths):
    # Each digit splits a box. A '+' and two indices encode a single leaf.
    trees = [
        ["S" if c.isdigit() else c for c in re.sub(r"\+..", "+", s)]
        for path in paths for s in strings(path)
    ]
    return count(trees)[0]


def report(name, folder, local=0):
    folder = ROOT / folder
    trees = [s.split() for s in strings(folder / "Plan.lean")]
    batches = {}
    for path in folder.glob("Batch*.lean"):
        plans = strings(path)
        if plans:
            plan, = plans
            batches[int(path.stem[5:])] = iter(plan.split())
    if len(trees) < 6:
        raise ValueError("missing global trees")
    if len(trees) > 6:
        local += count(trees[6:])[0]  # RID corner charts
    leaves, depth, kinds = count(trees[:6], batches)
    nodes = 2 * leaves - 6
    print(f"{name:28} {nodes:7,} {leaves:7,} {depth:5} {local:6,}  {dict(kinds)}")


if __name__ == "__main__":
    print(f"{'Solid':28}   Nodes  Leaves Depth  Local  Global leaf types")
    report("Rhombicosidodecahedron", "SmallerNopertKernel",
           chart_leaves(["SmallerNopert/RID/Plan.lean"]))
    report("Deltoidal hexecontahedron", "DeltoidalKernel",
           chart_leaves((ROOT / "DeltoidalKernel").glob("Chart*.lean")))
    blocks = (ROOT / "SnubCube/Blocks.lean").read_text()
    report("Snub cube", "SnubCube", len(re.findall(r"^def block\d+ :", blocks, re.M)))
    report("Snub dodecahedron", "SnubDodecahedron")
    report("Pentagonal hexecontahedron", "PentagonalHexecontahedron")
