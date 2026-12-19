```python
import ctypes.util, importlib.util, itertools, os, shutil, subprocess
from pathlib import Path
import networkx as nx

# Identify local census generators, canonical-labelling libraries, and census files.
names = ("genreg", "snarkhunter", "minibaum", "geng", "nauty-geng", "shortg",
         "nauty-shortg", "labelg", "nauty-labelg", "dreadnaut", "bliss",
         "sage", "g++", "clang++")
tools = {s: shutil.which(s) for s in names if shutil.which(s)}
print("tools", tools)
print("libraries", {s: ctypes.util.find_library(s) for s in ("nauty", "bliss", "igraph")})
print("modules", {s: bool(importlib.util.find_spec(s)) for s in
                  ("pynauty", "igraph", "graph_tool", "sage", "pysat")})
hits = []
for root, dirs, files in os.walk("."):
    dirs[:] = [s for s in dirs if not s.startswith(".")]
    for f in files:
        if f.endswith((".g6", ".s6", ".scd", ".g6.gz", ".s6.gz", ".scd.gz")) or any(
            t in f.lower() for t in ("cubic", "genreg", "snarkhunter", "nauty")):
            hits.append(str(Path(root) / f))
    if len(hits) >= 60:
        break
print("local census resources", hits[:60])

# Verify the palette-independent obstruction before using it as a filter.
H = nx.from_graph6_bytes(b"FFqbG")
N = [tuple(H[v]) for v in range(len(H))]
counts = [0] * (len(H) + 1)
proper = [0] * len(counts)
def partitions(c, k):
    v = len(c)
    if v == len(H):
        proper[k] += 1
        if all(len(ns) != 3 or len({c[w] for w in ns}) == 2 for ns in N):
            counts[k] += 1
        return
    for a in range(k + 1):
        if all(w >= v or c[w] != a for w in N[v]):
            partitions(c + (a,), max(k, a + 1))
partitions((), 0)
print("FFqbG neighbours", N, "proper partitions by k", proper,
      "admissible by k", counts)
assert not any(counts)

if "genreg" in tools:
    p = subprocess.run([tools["genreg"]], capture_output=True, timeout=5)
    print("genreg usage", (p.stdout + p.stderr).decode(errors="replace")[:4000])
geng = tools.get("geng") or tools.get("nauty-geng")
if geng:
    # Benchmark streaming rather than count-only mode; the solver needs each graph.
    for n in (20, 22):
        try:
            p = subprocess.run([geng, "-cq", "-d3", "-D3", str(n)], capture_output=True, timeout=4)
            data = p.stdout
            print("geng return", p.returncode, p.stderr[:200])
        except subprocess.TimeoutExpired as e:
            data = e.stdout or b""
        print("geng four-second prefix", n, data.count(b"\n"), data.split(b"\n", 1)[0][:64])
```
