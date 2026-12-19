```python
from collections import Counter
from ctypes.util import find_library
from importlib.util import find_spec
from shutil import which
import networkx as nx

E = [(4*j+i, 4*j+(i+1)%4) for j in range(2) for i in range(4)]
E += [(i,4+i) for i in range(4)] + [(0,2),(5,7)]
G = nx.Graph(E)
idx = {frozenset(e):i for i,e in enumerate(E)}
def edgebit(u,v):
    return 1 << idx[frozenset((u,v))]
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b
C = set()
def walk(start,u,seen,mask):
    for v in G[u]:
        if v == start and seen.bit_count() >= 3:
            C.add(mask | edgebit(u,v))
        elif v > start and not (seen >> v & 1):
            walk(start,v,seen | 1<<v,mask | edgebit(u,v))
for v in G:
    walk(v,v,1<<v,0)
C = sorted(C,key=lambda m:(m.bit_count(),m))
perms = [[idx[frozenset((f[u],f[v]))] for u,v in E]
         for f in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()]
def perm_table(p):
    t = [0]*(1<<len(E))
    for m in range(1,len(t)):
        b = m & -m
        t[m] = t[m-b] | 1<<p[b.bit_length()-1]
    return t
P = [perm_table(p) for p in perms]
orbit = [min(vals) for vals in zip(*P)]
reps = sorted(set(orbit))
cuts = sorted({sum(1<<j for j,(u,v) in enumerate(E) if (s>>u ^ s>>v)&1)
               for s in range(256)})
sig = {p:min(orbit[p^c] for c in cuts) for p in reps}
sigreps = sorted(set(sig.values()))
print("edges in bit order:",E)
print("planar:",nx.check_planarity(G)[0],"cycles by size:",sorted(Counter(c.bit_count() for c in C).items()))
print("automorphisms:",len(perms),"parity orbits:",len(reps),
      "switching+automorphism orbits:",len(sigreps))

# Homogeneous slice dk=1/2, dL >= 0, dL(C) >= 1 for every odd C.
# Its minimal integral covers are precisely the minimal violation masks p XOR cut.
# Check this directly against the odd cycles, by blocker involution on all 2^14 masks.
def upclosure(gens):
    a = bytearray(1<<len(E))
    for g in gens:
        a[g] = 1
    for i in range(len(E)):
        h = 1<<i
        for m in range(len(a)):
            if m&h and a[m^h]:
                a[m] = 1
    return a
summary = []
for p in sigreps:
    odd = [c for c in C if (c&p).bit_count()%2]
    masks = sorted((p^c for c in cuts),key=int.bit_count)
    joins = []
    for m in masks:
        if not any(j&m == j for j in joins):
            joins.append(m)
    possible = upclosure(joins)
    avoids_odd = upclosure(odd)
    full = (1<<len(E))-1
    assert all(possible[m] == 1-avoids_odd[full^m] for m in range(full+1))
    # A violation mask gives a homogeneous terminal coloring: equal mass 1/2
    # on a terminal subset and its complement, hence all memberships are 1/2.
    summary.append((p,len(odd),len(joins),sum(v==p for v in sig.values())))
print("signature, odd cycles, minimal homogeneous masks, parity orbits:",summary)
print("local polyhedral tools:",
      {t:which(t) for t in ("lrs","redund","cddexec","cddexec_gmp","normaliz","ppl_lcdd","glpsol")},
      {t:find_library(t) for t in ("cddgmp","cdd","gmp","glpk","ppl_c")},
      {t:bool(find_spec(t)) for t in ("cdd","ppl","highspy","swiglpk","PyNormaliz")})
```
