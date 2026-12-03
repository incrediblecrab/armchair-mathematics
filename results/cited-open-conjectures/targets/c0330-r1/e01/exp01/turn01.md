```python
from itertools import combinations, permutations
from math import comb
from pathlib import Path

def enumerate_saturation(n, target):
    pairs = list(combinations(range(n), 2))
    bit = {edge: 1 << i for i, edge in enumerate(pairs)}
    copies = {
        sum(bit[tuple(sorted((p[u], p[v])))] for u, v in target)
        for p in permutations(range(n))
    }
    has_copy = [any(g & h == h for h in copies) for g in range(1 << len(pairs))]
    minima = {}
    for mode in ("existing", "missing"):
        saturated = [
            g for g, contains in enumerate(has_copy)
            if not contains and all(
                has_copy[g | b] for b in bit.values()
                if bool(g & b) == (mode == "existing")
            )
        ]
        minima[mode] = min(g.bit_count() for g in saturated)
        print(f"n={n}, {mode}: {len(saturated)} labeled saturated graphs; "
              f"minimum={minima[mode]}; edgeless saturated={0 in saturated}")
    return minima

path = [(0, 1), (1, 2)]
join = (list(combinations(range(3), 2))
        + [(u, v) for u in range(3) for v in range(3, 6)]
        + [(3, 4), (4, 5)])
p = enumerate_saturation(3, path)
j = enumerate_saturation(6, join)
for mode in p:
    print(f"{mode}: LHS={j[mode]}, RHS={comb(3, 2) + 3*(6-3) + p[mode]}")

patterns = ("*2610.34990*", "*[Ss]aturation*.pdf", "*[Ss]aturation*.tex",
            "paper.pdf", "paper.tex", "main.pdf", "main.tex")
print("Local original-source candidates:",
      sorted({f.name for pat in patterns for f in Path(".").glob(pat) if f.is_file()}))
```
