```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="mader12_"))
source = r'''
from itertools import permutations, product
from functools import lru_cache
import networkx as nx

B = range(6)
pc = int.bit_count
bits = [[i for i in B if s >> i & 1] for s in range(64)]
perms = [tuple(sum(1 << p[i] for i in bits[s]) for s in range(64))
         for p in permutations(B)]

@lru_cache(None)
def canon(a):
    return min(tuple(sorted(t[r] for r in a)) for t in perms)

def tr(a):
    return tuple(sum(1 << i for i in B if a[i] >> j & 1) for j in B)

def unions(a):
    out = [0]*64
    for s in range(1,64):
        out[s] = out[s & (s-1)] | a[(s & -s).bit_length()-1]
    return out

def matching(a):
    u = unions(a)
    return 6 - max(pc(s)-pc(u[s]) for s in range(64))

def forests():
    comps = {}
    for n in range(1,13):
        trees = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
        comps[n] = []
        for g in trees:
            if max(dict(g.degree()).values()) > 4:
                continue
            col = nx.bipartite.color(g)
            for k in (0,1):
                ys = [v for v in g if col[v] == k]
                xs = [v for v in g if col[v] != k]
                if max(len(ys),len(xs)) <= 6:
                    comps[n].append((len(xs), tuple(sum(1 << j for j,x in enumerate(xs)
                                                       if g.has_edge(y,x)) for y in ys)))
    by = {10:set(),11:set()}
    for h in by:
        sizes = [(12,)] if h == 11 else [(s,12-s) for s in range(1,7)]
        for size in sizes:
            for pieces in product(*(comps[n] for n in size)):
                if sum(t for t,a in pieces)!=6 or sum(len(a) for t,a in pieces)!=6:
                    continue
                a=[]; off=0
                for t,r in pieces:
                    a.extend(v << off for v in r)
                    off += t
                a=tuple(a)
                if matching(a)<6:
                    by[h].add(canon(a))
    return {h:sorted(v) for h,v in by.items()}

def bridges():
    v = {canon((1,2,4,0,0,0))}
    by = {}
    for ell in (4,5):
        w = set()
        for a in v:
            for i,j in product(B,repeat=2):
                if a[i] >> j & 1: continue
                b = list(a); b[i] |= 1 << j
                if max(map(pc,b))<=3 and max(map(pc,tr(b)))<=3:
                    w.add(canon(tuple(b)))
        v = w
        by[ell] = sorted(w)
    return by

# For a closed light cut, I is its set of Y tails, J its opposing X heads,
# U its X tails, W its opposing Y heads. P and Q include their diagonals.
# Return all heavy rectangles with one arc and all shore-size splits still
# possible using the fixed H margins and both internal perfect matchings.
def rectangles(H):
    T=tr(H); hu=unions(H)
    out={(i,j):[] for i in B for j in bits[H[i]]}
    for I in range(1,64):
        for J in range(1,64):
            hit=hu[I]&J
            if pc(hit)!=1: continue
            j=hit.bit_length()-1
            r=I&T[j]
            if pc(r)!=1: continue
            i=r.bit_length()-1
            for ux in (4,5,6):
                u=ux-pc(J); w=10-ux-pc(I)
                if 0<=u<=1+min(pc(T[jj]) for jj in bits[J]) and \
                   0<=w<=1+min(pc(H[ii]) for ii in bits[I]):
                    out[i,j].append((I,J,u,w))
    return out
'''
(work/"common.py").write_text(source)
import sys, json
sys.path.insert(0,str(work))
from common import *
from collections import Counter
H=forests(); F=bridges()
(work/"classes.json").write_text(json.dumps([H,F]))
print("work", work)
for h,cl in H.items():
    reps=[a for a in cl if a<=canon(tr(a))]
    hist=Counter()
    for a in reps:
        q=rectangles(a)
        hist[min(map(len,q.values()))]+=1
    print("ell,h",h-6,h,"unmatched H classes",len(cl),"up to reversal",len(reps),
          "F classes",len(F[h-6]),"minimum options per edge",sorted(hist.items()))
```


