"""Find paths in the Lean type-and-term references emitted by Edges.lean."""
from collections import defaultdict, deque
from pathlib import Path

g = defaultdict(set)
for line in Path("edges.tsv").read_text().splitlines():
    a, b = line.split("\t")
    g[a].add(b)
print(len(g), "project declarations with project edges,", sum(map(len, g.values())), "edges")
print("Shortest project paths. FixedCore. omitted.")
def paths(root):
    root = "FixedCore." + root
    queue = deque([root])
    seen = {root: [root]}
    while queue:
        n = queue.popleft()
        for m in sorted(g[n]):
            if m not in seen:
                seen[m] = seen[n] + [m]
                queue.append(m)
    if root not in g:
        raise RuntimeError(root)
    return seen

caps = "Third.finite_caps"
grid = "Window.rescue"
low = "Window.low_iff"
for root, positive, negative in (
        ("Third.Family.cutoff", [low, grid, caps], ["Exposure.cap"]),
        ("Third.Family.sharp", [caps, "Third.saturated_returns", "separation"],
         [low, "Third.eighth", "Window.obstruction", grid, "Exposure.cap"]),
        ("Exposure.bounded_rosters", [grid, "separation"], [caps, low, "Third.eighth"])):
    reach = paths(root)
    print("\n",root, len(reach),"project names including root")
    for stem in positive:
        name = "FixedCore." + stem
        if name not in reach:
            raise RuntimeError("expected path to " + name)
        print(" -> ".join(n.removeprefix("FixedCore.") for n in reach[name]))
    for stem in negative:
        if "FixedCore." + stem in reach:
            raise RuntimeError("unexpected path to " + stem)
    print("No project path to", ", ".join(negative))
if any("OrdinaryBridge" in key or ".Ordinary." in key for key in g):
    raise RuntimeError("unwanted bridge import")
print("Checked")
