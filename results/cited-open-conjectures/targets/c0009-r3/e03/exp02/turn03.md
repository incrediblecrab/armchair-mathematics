```python
from pathlib import Path
from itertools import combinations, permutations, product
import re
import zipfile
import networkx as nx

# The first lookup skipped cwd entirely if it was home or /. In those
# locations check only task-named entries, not unrelated users' files.
cwd = Path.cwd()
artifacts = set()
for base in (cwd, cwd / "data", cwd / "workspace", Path("/mnt/data")):
    if base.is_dir():
        for pattern in ("ref-dih-ram-num*", "parsed_graphs", "kissat_output",
                        "*palt*8*k*4*24*", "*ref*palt*8*k*4*"):
            artifacts.update(p for p in base.glob(pattern) if not p.is_symlink())

def target(name):
    s = str(name).lower()
    return ("palt" in s and "ref" in s and
            {"4", "8", "24"} <= set(re.findall(r"\d+", s)) and
            re.search(r"(?:^|[^a-z])k(?:[^a-z]|$)", s) is not None)

def inspect(name, raw):
    raw = raw.strip().removeprefix(b">>graph6<<").strip()
    if not re.fullmatch(rb"W[?-~]{46}", raw):
        print("Matching file but not a single K24 graph6:", name)
        return
    G = nx.from_graph6_bytes(raw)
    print("Source:", name, "blue graph6:", raw.decode(), "blue edges:", G.size())
    failures = []
    for v in G:
        H = G.subgraph(list(G[v]))
        odd = [c for c in nx.cycle_basis(H) if len(c) % 2]
        assert bool(odd) == (not nx.is_bipartite(H))
        if odd:
            c = min(odd, key=len)
            assert all(G.has_edge(v, x) and G.has_edge(x, c[i-1])
                       for i, x in enumerate(c))
            failures.append((v, c))
    print("Nonbipartite neighborhoods:", [v for v, _ in failures])
    if failures:
        print("Certificate (hub, cyclic rim):", min(failures, key=lambda a: len(a[1])))

print("Task-named input entries:", sorted(map(str, artifacts)))
for p in sorted(artifacts):
    if p.is_file() and p.suffix.lower() == ".zip":
        with zipfile.ZipFile(p) as z:
            for info in z.infolist():
                if target(info.filename) and 0 < info.file_size < 4096:
                    inspect(info.filename, z.read(info))
    else:
        for f in (p.rglob("*") if p.is_dir() else [p]):
            if target(f) and not f.is_symlink() and f.is_file() and f.stat().st_size < 4096:
                inspect(f, f.read_bytes())

# Count the exact search space independently of the missing adjacency data.
# Rotation preserves the perimeter test, but not the red path test.
vertices = bytes(range(24))
linear = set()
generated = 0
for i, j, k in combinations(range(1, 24), 3):
    pieces = vertices[:i], vertices[i:j], vertices[j:k], vertices[k:]
    for oriented in product(*[(s, s[::-1]) for s in pieces]):
        for order in permutations(oriented):
            linear.add(b"".join(order))
            generated += 1

def circular_key(p):
    i = p.index(0)
    q = p[i:] + p[:i]
    return min(q, q[:1] + q[:0:-1])

assert generated == 680064 and all(p[::-1] in linear for p in linear)
print("Four-piece descriptions:", generated)
print("Distinct linear orders:", len(linear))
print("Distinct up to reversal (both red tests):", len(linear) // 2)
print("Distinct up to rotation and reversal (blue test):",
      len({circular_key(p) for p in linear}))
```
