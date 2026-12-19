```python
from pathlib import Path
from itertools import product, combinations
from collections import Counter
import os

# A generator may be called main.py, and a face list may use a graph-data suffix.
root = Path.cwd()
generic = {Path("/"), Path.home(), Path("/tmp"), Path("/var/tmp")}
starts = [root] if root.resolve() not in generic else [
    root / d for d in ("data", "inputs", "artifacts", "files") if (root / d).is_dir()
]
suffixes = {".py", ".ipynb", ".json", ".jsonl", ".txt", ".md", ".csv", ".dat",
            ".g6", ".s6", ".pkl", ".npz", ".gz", ".sage", ".cpp", ".c", ".js"}
graph_suffixes = {".g6", ".s6", ".pkl", ".npz"}
hits = []
inspected = 0
for start in starts:
    for folder, dirs, names in os.walk(start, followlinks=False):
        dirs[:] = [d for d in dirs if not d.startswith(".") and
                   d not in {"__pycache__", "node_modules", "site-packages", "venv"}
                   and not (Path(folder)/d).is_symlink()]
        for name in names:
            p = Path(folder)/name
            if name.startswith(".") or p.is_symlink() or not p.is_file():
                continue
            if p.suffix.lower() not in suffixes:
                continue
            inspected += 1
            by_name = (p.suffix.lower() in graph_suffixes or
                       any(s in name.lower() for s in ("seed", "12030002", "nonstack", "frame")))
            by_text = False
            if p.stat().st_size <= 4_000_000 and p.suffix.lower() not in graph_suffixes | {".gz"}:
                b = p.read_bytes().lower()
                by_text = any(s in b for s in (b"12030002", b"nonstack", b"non-stack"))
            if by_name or by_text:
                hits.append(str(p.relative_to(root)))
print("possible seed inputs:", hits[:60], "files inspected:", inspected)

# Exact existential projection to the rim, independently of exterior neighbors.
# Test all 256 labeled words: a missing midpoint color and rainbow triangles
# are necessary from the guard stars. Try the missing color on each guard to
# certify sufficiency even with NO help at the rim from exterior neighbors.
faces = [(0,1,4), (1,2,4), (2,3,4), (3,0,4)]
N = [set() for _ in range(9)]
for i, f in enumerate(faces):
    for u,v in combinations((*f,5+i), 2):
        N[u].add(v)
        N[v].add(u)
palette = set(range(4))
types = {(0,1,0,1): "A", (0,1,0,2): "B", (0,1,2,1): "C", (0,1,2,3): "D"}
support = Counter()
mid_counts = Counter()
witnesses = {}
for r in product(range(4), repeat=4):
    accepted = []
    for z in range(4):
        w = list(r) + [z]
        if any(len({w[u] for u in f}) != 3 for f in faces):
            continue
        for f in faces:
            w.append(next(iter(palette - {w[u] for u in f})))
        masks = [sum(1 << c for c in {w[u] for u in nb}) for nb in N]
        assert all(m.bit_count() >= min(3,len(nb)) for m,nb in zip(masks,N))
        accepted.append(("".join(map(str,w)), masks))
    projected = all(r[i] != r[(i+1)%4] for i in range(4)) and len(set(r)) < 4
    assert bool(accepted) == projected
    if accepted:
        ren = {}
        t = types[tuple(ren.setdefault(c,len(ren)) for c in r)]
        support[t] += 1
        mid_counts[t] += len(accepted)
        witnesses.setdefault(t, accepted[0])
print("accepted labeled rims:", dict(support), "canonical lifts:", dict(mid_counts))
print("BC canonical witnesses (word, neighborhood masks):", witnesses["B"], witnesses["C"])
even_even = {a+b for a in support for b in support}
for name,S in [("logged eight-star support", "AA AB BC BD CA CB DC DD"),
               ("logged 9,11 support", "BC BD DC DD")]:
    print(name, "intersect exact filled support:", sorted(set(S.split()) & even_even))
```
