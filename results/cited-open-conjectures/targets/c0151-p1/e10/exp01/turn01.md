```python
import os, shutil, subprocess, importlib.util, tempfile, itertools
import networkx as nx

tools = {s: shutil.which(s) for s in
         ("geng", "nauty-geng", "labelg", "nauty-labelg", "g++", "clang++")}
print("executables", tools)
print("modules", {s: importlib.util.find_spec(s) is not None
                  for s in ("pynauty", "igraph", "cvxpy", "highspy", "numba", "cffi")})
geng = tools["geng"] or tools["nauty-geng"]
if geng:
    h = subprocess.run([geng, "-help"], capture_output=True, text=True)
    print("\n".join(x for x in (h.stderr + h.stdout).splitlines()
                    if any(s in x for s in ("K4", "4-clique", "biconnect", "minimum degree"))))
    q = subprocess.run([geng, "-qk", "6"], capture_output=True)
    print("geng -k check", q.returncode, len(q.stdout.splitlines()), q.stderr[:250])

# Exact control for the two rewiring signs, including every legal subset.
# Q for the balanced triangle with weights 1/3 is J/9; AQ=2J/9.
from fractions import Fraction as F
p = F(4, 9)
for i in range(3):
    rest = [j for j in range(3) if j != i]
    scores = [sum((F(2, 9) for j in T), F(0))
              for k in range(3) for T in itertools.combinations(rest, k)]
    assert max(map(abs, scores)) == p and scores[-1] == p
print("triangle control: legal scores", scores)

# Exact atlas cross-check for the enumeration/reduction pipeline at small order.
def three_colorable(G):
    a = {i: set(G[i]) for i in G}
    col = {}
    def go():
        if len(col) == len(a):
            return True
        un = a.keys() - col.keys()
        def forbidden(i): return {col[j] for j in a[i] if j in col}
        i = max(un, key=lambda x: (len(forbidden(x)), len(a[x])))
        for c in set(range(3)) - forbidden(i):
            col[i] = c
            if go(): return True
            del col[i]
        return False
    return go()
def saturated(G):
    for i, j in nx.non_edges(G):
        common = set(G[i]) & set(G[j])
        if not any(common & set(G[k]) for k in common):
            return False
    return True
for n in (6, 7):
    graphs = [G for G in nx.graph_atlas_g() if len(G) == n
              and max(map(len, nx.find_cliques(G)), default=0) <= 3]
    nonmax = [G for G in graphs if not saturated(G)]
    hard = [G for G in nonmax if not three_colorable(G)
            and nx.is_connected(G) and nx.is_connected(nx.complement(G))
            and len({frozenset(G[i]) for i in G}) == n]
    print("atlas n,K4-free,nonmaximal,residual", n, len(graphs), len(nonmax), len(hard))
    if hard:
        print("first residual ID", nx.to_graph6_bytes(hard[0], header=False).strip().decode())
```
