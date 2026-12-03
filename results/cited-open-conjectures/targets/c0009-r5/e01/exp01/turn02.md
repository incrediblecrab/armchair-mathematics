```python
from itertools import combinations
from math import comb
from pathlib import Path
import re
import networkx as nx
import numpy as np
from pysat.solvers import Minisat22

def counts(B, a, b):
    # Reversing the sorted tuple reflects its rank labels, not the path traversal.
    zig = [i // 2 if i % 2 == 0 else a - 1 - i // 2 for i in range(a)]
    edges = list(zip(zig, zig[1:]))
    red = [0, 0]
    for t in combinations(range(len(B)), a):
        for d, s in enumerate((t, t[::-1])):
            red[d] += not any(B[s[i]][s[j]] for i, j in edges)
    U = np.triu(np.array(B, dtype=np.int64), 1)
    blue = int((U * np.linalg.matrix_power(U, b - 1)).sum())
    return (*red, blue)

def test_extensions(B, a, b):
    n = len(B)
    clauses = [set() for _ in range(n + 1)]
    zig = [i // 2 if i % 2 == 0 else a - 1 - i // 2 for i in range(a)]
    for walk, blue in [(zig, False), ([a-1-i for i in zig], False),
                       (list(range(b)) + [0], True)]:
        k = b if blue else a
        for r in range(k):
            fixed, incident = [], []
            def old(j):
                return j - (j > r)
            for i, j in zip(walk, walk[1:]):
                if r == i:
                    incident.append(old(j))
                elif r == j:
                    incident.append(old(i))
                else:
                    fixed.append((old(i), old(j)))
            sign = -1 if blue else 1
            for t in combinations(range(n), k - 1):
                if any(B[t[i]][t[j]] != blue for i, j in fixed):
                    continue
                clause = tuple(sorted(sign * (t[i] + 1) for i in incident))
                # Exactly these insertion gaps give the new vertex rank r.
                lo = t[r-1] + 1 if r else 0
                hi = t[r] if r < k - 1 else n
                for gap in range(lo, hi + 1):
                    clauses[gap].add(clause)

    for g, cs in enumerate(clauses):
        with Minisat22(bootstrap_with=sorted(cs)) as solver:
            if not solver.solve():
                D = nx.DiGraph()
                for c in sorted(cs):
                    x, y = c[0], c[-1]
                    D.add_edges_from([(-x, y), (-y, x)])
                v = next(i for s in nx.strongly_connected_components(D)
                         for i in sorted(s) if i > 0 and -i in s)
                print("gap", g, "UNSAT", len(cs), "distinct clauses; implication paths",
                      nx.shortest_path(D, v, -v), nx.shortest_path(D, -v, v))
                continue
            model = set(solver.get_model() or [])
        C = [[False] * (n + 1) for _ in range(n + 1)]
        for i, j in combinations(range(n + 1), 2):
            if g in (i, j):
                h = j if i == g else i
                color = (1 + h - (h > g)) in model
            else:
                color = B[i - (i > g)][j - (j > g)]
            C[i][j] = C[j][i] = color
        cert = counts(C, a, b)
        assert cert == (0, 0, 0), (g, cert)
        print("gap", g, "SAT; certificate", cert, "ordered blue edges",
              [(i, j) for i, j in combinations(range(n + 1), 2) if C[i][j]])

# Check the contents, not just the names, of the two files found in turn 1.
for a, b in [(8, 4), (6, 6)]:
    N = (a - 1) * (2*b - 1) // 2
    n = N - 1
    bits = comb(n, 2)
    chars = (bits + 5) // 6
    padding = 6 * chars - bits
    pattern = rb"(?=(" + bytes([63+n]) + rb"[\x3f-\x7e]{%d}))" % chars
    candidates = {}
    for filename in ("script.py", "out.txt"):
        p = Path(filename)
        if p.is_file() and not p.is_symlink():
            for m in re.finditer(pattern, p.read_bytes()):
                raw = m[1]
                if (raw[-1] - 63) % (1 << padding) == 0:
                    candidates.setdefault(raw, set()).add(filename)
    print((a, b), "candidate graph6 strings:", len(candidates),
          "pre-pruning clause occurrences across all gaps:",
          N * (2 * comb(n, a-1) + comb(n, b-1)))
    for raw, sources in candidates.items():
        G = nx.from_graph6_bytes(raw)
        B = nx.to_numpy_array(G, nodelist=range(n), dtype=bool).tolist()
        base = counts(B, a, b)
        print("source", sorted(sources), "graph6", raw, "base counts", base)
        if base == (0, 0, 0):
            test_extensions(B, a, b)
```
