```python
from pathlib import Path
from collections import Counter
import gzip
import re
import networkx as nx

# Check text-source formats omitted by the first pass, without leaving the task directory.
root = Path.cwd()
extensions = {".md", ".rst", ".ltx", ".xml", ".xhtml", ".htm", ".ps", ".bib"}
checked = Counter()
hits = 0
if root not in {Path(root.anchor), Path.home()}:
    for folder, dirs, names in root.walk(follow_symlinks=False):
        dirs[:] = [d for d in dirs if not d.startswith(".") and
                   d not in {"node_modules", "__pycache__", "venv", "site-packages"}]
        for name in names:
            p = folder / name
            if p.is_symlink() or not p.is_file() or p.stat().st_size > 16_000_000:
                continue
            compressed = p.suffix.lower() == ".gz"
            ext = Path(p.stem).suffix.lower() if compressed else p.suffix.lower()
            if ext not in extensions and not (compressed and ext in {".tex", ".txt"}):
                continue
            checked[ext] += 1
            if compressed:
                with gzip.open(p, "rb") as f:
                    data = f.read(16_000_000)
            else:
                data = p.read_bytes()
            text = data.decode("utf-8", errors="replace")
            words = re.sub(r"[^a-z0-9]+", " ", text.lower())
            title = r"independent sets in triangle free cubic planar graphs"
            if not re.search(title, words):
                continue
            hits += 1
            in_front = bool(re.search(title, words[:5000]))
            print("Title match:", p.relative_to(root), "near start:", in_front,
                  "bibliography only:", ext == ".bib")
            if in_front and ext != ".bib":
                for i, page in enumerate(text.split("\f"), 1):
                    norm = re.sub(r"\s+", " ", page.lower())
                    for m in re.finditer(r"\b(?:theorem|conjecture|corollary)\s+\d+(?:\.\d+)*", norm):
                        window = norm[m.start():m.end()+320]
                        flags = re.findall(r"subcubic|cubic|planar|triangle.free|maximum degree"
                                           r"|fractional|3\s*/\s*8|8\s*/\s*3", window)
                        if flags:
                            print("File page", i, m.group(), flags)
print("Additional source formats checked:", dict(checked), "title matches:", hits)

# Test what cubic completion preserves, using the tight strictly subcubic example.
G = nx.cycle_graph(8)
G.add_edges_from([(0, 4), (1, 5)])
cap = nx.Graph((u, u ^ (1 << k)) for u in range(8) for k in range(3))
cap.remove_edge(0, 1)
cap.add_edges_from([(0, 8), (8, 1)])

def alpha(F, forbidden=()):
    vertices = sorted(set(F) - set(forbidden))
    index = {v: i for i, v in enumerate(vertices)}
    edges = [(1 << index[u]) | (1 << index[v]) for u, v in F.edges
             if u in index and v in index]
    return max(s.bit_count() for s in range(1 << len(vertices))
               if all((s & e) != e for e in edges))

a0, a1 = alpha(cap), alpha(cap, [8])
H = G.copy()
D = 0
for v, degree in G.degree:
    for _ in range(3 - degree):
        offset = 8 + 9 * D
        H.add_edges_from((offset + a, offset + b) for a, b in cap.edges)
        H.add_edge(v, offset + 8)
        D += 1
assert set(dict(H.degree()).values()) == {3}
assert nx.check_planarity(H)[0] and not any(nx.triangles(H).values())
assert a0 == a1
# Each cap contributes the same optimum even if its port is forbidden.
aG = alpha(G)
aH = aG + D * a0
print("cap alpha (port unrestricted, forbidden):", (a0, a1))
print("G: n, alpha, 8*alpha-3*n:", len(G), aG, 8*aG-3*len(G))
print("cubic H: n, alpha, 8*alpha-3*n:", len(H), aH, 8*aH-3*len(H))
# With weight 1 on G and 0 on new vertices, restriction and extension
# by the empty set on the caps give equality of the weighted optima.
print("H with weights 1 on G, 0 elsewhere: total, alpha_w, 8*alpha_w-3*total:",
      len(G), aG, 8*aG-3*len(G))
```
