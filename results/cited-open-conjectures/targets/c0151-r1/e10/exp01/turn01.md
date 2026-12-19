```python
import itertools as it, math, shutil, tempfile
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
import importlib.util
import numpy as np
import networkx as nx
import sympy as sp

work = Path(tempfile.mkdtemp(prefix="k4_trace_audit_"))
print("workspace:", work, flush=True)
print("optional solvers:", {s: bool(importlib.util.find_spec(s)) for s in
      ("cvxpy", "clarabel", "scs", "cvxopt", "mosek", "highspy")})
print("executables:", {s: shutil.which(s) for s in ("geng", "nauty-geng", "c++", "csdp")})

# Bit (j choose 2)+i is edge ij, i<j.
pairs = list(it.combinations(range(8), 2))
def eb(i, j):
    i, j = sorted((i, j))
    return 1 << (j*(j-1)//2+i)
bits = np.array([eb(i,j) for i,j in pairs], dtype=np.int64)
ii, jj = np.array(pairs).T

@lru_cache(None)
def tie_orders(shape):
    groups, offset = [], 0
    for size, fixed in shape:
        block = tuple(range(offset, offset+size))
        groups.append([block] if fixed else list(it.permutations(block)))
        offset += size
    return np.array([sum(p, ()) for p in it.product(*groups)], dtype=np.int8)

def canonical8(rows):
    colors = [r.bit_count() for r in rows]
    while True:
        sig = [(colors[v], tuple(sorted(colors[w] for w in range(8)
                                      if rows[v] >> w & 1))) for v in range(8)]
        ids = {s:i for i,s in enumerate(sorted(set(sig)))}
        c = [ids[s] for s in sig]
        if len(set(c)) == len(set(colors)):
            break
        colors = c
    groups = [[v for v in range(8) if c[v] == a] for a in range(len(ids))]
    shape = tuple((len(g), all(not ((rows[g[0]] ^ rows[w]) &
                              ~((1 << g[0]) | (1 << w)))) for w in g))
                  for g in groups)
    p = np.array(sum(groups, []), dtype=np.int8)[tie_orders(shape)]
    adj = np.array(rows, dtype=np.int64)
    return int(np.min(((adj[p[:,ii]] >> p[:,jj]) & 1) @ bits))

graphs = set()
parents = 0
for H in nx.graph_atlas_g():
    if len(H) != 7:
        continue
    r = [sum(1 << w for w in H[v]) for v in range(7)]
    tri = [sum(1<<v for v in t) for t in it.combinations(range(7), 3)
           if all(r[a] >> b & 1 for a,b in it.combinations(t, 2))]
    if any(r[a] & r[b] & r[c] for a,b,c in it.combinations(range(7), 3)
           if all(r[u] >> v & 1 for u,v in ((a,b),(b,c),(a,c)))):
        continue
    parents += 1
    for mask in range(128):
        d = mask.bit_count()
        if any((t & mask) == t for t in tri):
            continue
        if any(r[i].bit_count()+((mask>>i)&1) < d for i in range(7)):
            continue
        # Every graph has a minimum-degree vertex that can serve as vertex 7.
        rr = [x | (((mask>>i)&1)<<7) for i,x in enumerate(r)] + [mask]
        graphs.add(canonical8(rr))
G = np.array(sorted(graphs), dtype=np.int64)
print("unlabeled K4-free graphs on 7,8 slots:", parents, len(G), flush=True)

y = sp.Symbol("y")
f = sp.Poly(y**2*(1+y)**2*(45-40*y+4*y**2+7*y**3-2*y**4)/45, y)
alpha = [F(f.nth(k))*3**k for k in range(2,9)]
counts = []
den = []
for k in range(2,9):
    cycles = []
    for S in it.combinations(range(8), k):
        for p in it.permutations(S[1:]):
            if k > 2 and p[0] > p[-1]:
                continue
            q = (S[0],)+p
            cycles.append(sum({eb(q[i-1],q[i]) for i in range(k)}))
    cyc = np.array(cycles, dtype=np.int64)
    den.append(len(cyc))
    counts.append(np.concatenate([((g[:,None]&cyc)==cyc).sum(axis=1)
                                  for g in np.array_split(G, 64)]))
C = np.stack(counts, axis=1)
w = [a/d for a,d in zip(alpha,den)]
D = math.lcm(*(x.denominator for x in w))
slack = 4*D-C @ np.array([int(x*D) for x in w], dtype=np.int64)

bad_triples = np.zeros(len(G), dtype=np.int64)
for s in it.combinations(range(8), 3):
    e = sum(((G & eb(a,b)) != 0).astype(np.int64) for a,b in it.combinations(s,2))
    bad_triples += (e == 1)
tight = bad_triples == 0
assert tight.sum() == 10
# Check the sampling convention on the balanced three-color template:
# each color word gives a graph on distinct slots, even for equal colors.
def mp_mask(word):
    return sum(eb(i,j) for i,j in pairs if word[i]!=word[j])
def part_sizes(mask):
    return tuple(sorted({tuple(j for j in range(8)
                               if i==j or not mask & eb(i,j))
                         for i in range(8)}))
by_sizes = {tuple(sorted(map(len,part_sizes(int(g))))):int(s)
            for g,s in zip(G[tight], slack[tight])}
freq = Counter(tuple(sorted(Counter(u).values())) for u in it.product(range(3),repeat=8))
assert sum(freq[p]*s for p,s in by_sizes.items()) == 0
np.savez_compressed(work/"rows.npz", G=G, counts=C, cycle_den=den,
                    raw_slack=slack, scale=D, tight=tight)
print("coefficients of t(C_k), k=2..8:", list(map(str,alpha)))
print("distinct-slot cycle denominators:", den)
print("raw 4-trace coefficient range:", str(F(int(slack.min()),D)),
      str(F(int(slack.max()),D)), "; negative rows:", int((slack<0).sum()))
print("multipartite raw coefficients:", [(p,str(F(s,D))) for p,s in sorted(by_sizes.items())])
print("exact balanced-tripartite weighted mean slack: 0")
```
