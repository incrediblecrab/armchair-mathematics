```python
from collections import Counter
from itertools import combinations
from random import Random
from shutil import which
from importlib.util import find_spec
import networkx as nx

print("available generators/compilers:",
      [x for x in ("geng", "nauty-geng", "genreg", "g++", "clang++") if which(x)])
print("available canonicalizers:",
      [x for x in ("pynauty", "igraph", "sage", "rdkit") if find_spec(x)])

n = 16
V = (1 << n) - 1
Slist = [sum(1 << v for v in s) for k in range(3)
         for s in combinations(range(n), k)]
assert len(Slist) == 137

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def reach(A, allowed, u):
    todo = seen = 1 << u
    while todo:
        b = todo & -todo
        todo ^= b
        new = A[b.bit_length() - 1] & allowed & ~seen
        todo |= new
        seen |= new
    return seen

# Four diamonds; the absent internal edge joins ports 4i and 4i+1.
G = nx.Graph()
for i in range(4):
    a = 4*i
    G.add_edges_from((a+u, a+v) for u, v in combinations(range(4), 2)
                     if (u, v) != (0, 1))
    G.add_edge(a+1, (a+4) % n)
H = [sum(1 << v for v in G[u]) for u in range(n)]
assert nx.is_connected(G) and all(x.bit_count() == 3 for x in H)
autos = [tuple(f[u] for u in range(n)) for f in
         nx.algorithms.isomorphism.GraphMatcher(G, G).isomorphisms_iter()]

# A cut of a quotient is a union of components versus its complement.
# Keep the deletion set implicit in L,R; for connectivity and matching
# criticality, cuts need only be listed up to exchanging L with R.
cuts = set()
sep = [0]*n
component_hist = Counter()
for S in Slist:
    rem = V ^ S
    cs = []
    while rem:
        c = reach(H, rem, (rem & -rem).bit_length()-1)
        cs.append(c)
        rem ^= c
    component_hist[len(cs)] += 1
    for z in range(1 << (len(cs)-1)):
        L = cs[0] | sum(c for j,c in enumerate(cs[1:]) if (z >> j) & 1)
        R = V ^ S ^ L
        if R:
            cuts.add((L,R))
            for u in bits(L):
                sep[u] |= R
            for u in bits(R):
                sep[u] |= L
assert all(not (H[u] & sep[u]) for u in range(n))

# Bit o of an integer represents orientation o. For edge i=(u,v),
# orientation bit 0 means u->v and bit 1 means v->u.
ALL = (1 << 256)-1
flips = [sum(1 << o for o in range(256) if (o >> i) & 1) for i in range(8)]

def screen(P):
    good = ALL
    crit = [0]*8
    for L,R in cuts:
        for A,B in ((L,R),(R,L)):
            present = []
            for i,(u,v) in enumerate(P):
                if A & (1<<u) and B & (1<<v):
                    present.append((i, ALL ^ flips[i]))
                elif A & (1<<v) and B & (1<<u):
                    present.append((i, flips[i]))
            none = ALL
            for _,m in present:
                none &= ~m
            good &= ~none
            # Unique outgoing matching arc. Keep parallel quotient arcs distinct.
            prefix = ALL
            suffix = [ALL]*(len(present)+1)
            for j in reversed(range(len(present))):
                suffix[j] = suffix[j+1] & ~present[j][1]
            for j,(i,m) in enumerate(present):
                crit[i] |= prefix & m & suffix[j+1]
                prefix &= ~m
    return good,crit

def check_direct(P,o):
    A = H[:]
    for i,(u,v) in enumerate(P):
        if o >> i & 1:
            u,v = v,u
        A[u] |= 1<<v
    pred = [sum(1<<u for u in range(n) if A[u] & (1<<v)) for v in range(n)]
    assert Counter((A[u].bit_count(),pred[u].bit_count()) for u in range(n)) == {(3,4):8,(4,3):8}
    for S in Slist:
        rem = V ^ S
        root = (rem & -rem).bit_length()-1
        assert reach(A,rem,root) == reach(pred,rem,root) == rem
    dispensable = []
    witnesses = []
    for u in range(n):
        for v in bits(A[u]):
            old = A[u]
            A[u] ^= 1<<v
            for S in Slist:
                if S & ((1<<u)|(1<<v)):
                    continue
                L = reach(A,V^S,u)
                if not L & (1<<v):
                    witnesses.append((u,v,S,L))
                    break
            else:
                dispensable.append((u,v))
            A[u] = old
    return A,dispensable,witnesses

def pair_key(P,f):
    return tuple(sorted((min(f[u],f[v]),max(f[u],f[v])) for u,v in P))

rng = Random(160308)
orbits = set()
hist = Counter()
survivor_hist = Counter()
best = -1
while len(orbits) < 128:
    p = list(range(n))
    rng.shuffle(p)
    P = tuple(sorted(tuple(sorted(p[i:i+2])) for i in range(0,n,2)))
    if not all(sep[u] & (1<<v) for u,v in P):
        continue
    key = min(pair_key(P,f) for f in autos)
    if key in orbits:
        continue
    orbits.add(key)
    good,crit = screen(key)
    for o in bits(good):
        c = sum((x >> o) & 1 for x in crit)
        hist[c] += 1
        if c > best or c == 8:
            A,disp,wit = check_direct(key,o)
            assert sum(not (H[u] & (1<<v)) for u,v in disp) == 8-c
            if c > best:
                best = c
                exemplar = (key,o,A,disp)
            if c == 8:
                survivor_hist[len(disp)] += 1
                if not disp:
                    print("COUNTEREXAMPLE masks:", A, "witnesses (u,v,S,L):", wit)
                    raise SystemExit

print("H masks:", H, "automorphisms:", len(autos))
print("H-S component counts:", sorted(component_hist.items()),
      "eligible nonedges:", sum(x.bit_count() for x in sep)//2)
print("inequivalent (H,P):", len(orbits), "orientations:", 256*len(orbits))
print("failed strong 3-connectivity:", 256*len(orbits)-sum(hist.values()))
print("passed all 137, by number of critical matching arcs:", sorted(hist.items()))
print("all eight critical:", hist[8], "by dispensable H arcs:", sorted(survivor_hist.items()))
if best >= 0:
    print("best pilot example (P,orientation,out-masks,dispensable arcs):", exemplar)
```
