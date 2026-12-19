```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations
from math import prod
import numpy as np
import sympy as sp

def edge(a, b):
    return min(a, b), max(a, b)

T = [edge((a+s)%15, (b+s)%15) for s in (0,5,10)
     for a,b in ((0,5),(0,2),(2,5),(2,4))]
ix = {e:i for i,e in enumerate(T)}
bd = {edge(i,(i+1)%15) for i in range(15)}
B = np.zeros((12,12), dtype=np.int64)
for a,b,c in combinations(range(15),3):
    es = [edge(a,b),edge(b,c),edge(c,a)]
    if all(e in ix or e in bd for e in es):
        for e,f in zip(es,es[1:]+es[:1]):
            if e in ix and f in ix:
                B[ix[e],ix[f]] += 1
                B[ix[f],ix[e]] -= 1
V = np.array(sp.Matrix(B).inv(), dtype=np.int64)
assert np.array_equal(B@V, np.eye(12,dtype=np.int64))
dirs = [j for j in range(12) if int(V[[0,4,8],j].sum())%2]
print("seed", T, "tested directions", [T[j] for j in dirs], flush=True)

@cache
def p(e):
    if e in bd:
        return {(0,)*12:1}
    if e in ix:
        return {tuple(int(i==ix[e]) for i in range(12)):1}
    a,b = e
    for (c,d),j in ix.items():
        if a<c<b<d or c<a<d<b:
            out = Counter()
            for g,k in ((edge(a,c),edge(b,d)),(edge(a,d),edge(b,c))):
                for x,m in p(g).items():
                    for y,n in p(k).items():
                        out[tuple(x[i]+y[i]-int(i==j) for i in range(12))] += m*n
            return out
    raise AssertionError(e)

verts = [1,3,6,8,11,13]
F = [edge(a,b) for a,b in zip(verts,verts[1:]+verts[:1])] + [(1,8)]
fac = []
for e in F:
    P = p(e)
    X = np.array(list(P),dtype=np.int64) @ V.T
    o = X.min(axis=0)
    fac.append((o,X-o,np.array(list(P.values()),dtype=np.int64)))

def strides(shape):
    return np.array([prod(int(d) for d in shape[i+1:]) for i in range(len(shape))],
                    dtype=np.int64)

def run(name, ids):
    origin = sum(fac[i][0] for i in ids)
    shape = tuple(map(int,1+sum(fac[i][1].max(axis=0) for i in ids)))
    hs = strides(shape)
    enc = [dict(zip(map(int,fac[i][1]@hs),map(int,fac[i][2]))) for i in ids]
    N = len(enc)
    def cost(mask):
        s,t = (prod(len(enc[i]) for i in range(N) if ((mask>>i)&1)==b) for b in (0,1))
        return max(s,t),abs(s-t)
    mask = min(range(1,2**N-1,2),key=cost)
    def half(b):
        P = {0:1}
        for i,E in enumerate(enc):
            if ((mask>>i)&1)==b:
                D = defaultdict(int)
                for k,v in P.items():
                    for l,w in E.items():
                        D[k+l] += v*w
                P = D
        return P
    P,Q = half(1),half(0)
    if len(P)>len(Q):
        P,Q = Q,P
    expected_mass = prod(sum(E.values()) for E in enc)
    grid = np.zeros(prod(shape),dtype=np.int64)
    k = np.fromiter(Q,dtype=np.int64)
    w = np.fromiter(Q.values(),dtype=np.int64)
    for u,v in P.items():
        grid[u+k] += v*w
    assert int(grid.sum()) == expected_mass
    occ = np.flatnonzero(grid)
    co = grid[occ]
    H = np.column_stack(np.unravel_index(occ,shape))
    X = (H+origin) @ B.T
    assert np.array_equal(X@V.T, H+origin)
    del grid,H
    lo = X.min(axis=0)
    spans = X.max(axis=0)-lo+1
    assert prod(map(int,spans)) < 2**63
    es = strides(spans)
    packed = (X-lo)@es
    print(name,"occupied Laurent exponents",len(X),"mass",expected_mass,flush=True)
    total_hist = Counter()
    best = None
    tests = gaps = nbadlc = nbaduni = 0
    for j in dirs:
        q = X[:,j]
        off = packed-(q-lo[j])*es[j]
        perm = np.lexsort((q,off))
        k,t,c = off[perm],q[perm],co[perm]
        same = k[1:]==k[:-1]
        starts = np.r_[0,np.flatnonzero(~same)+1]
        ends = np.r_[starts[1:],len(k)]
        rid = np.cumsum(np.r_[True,~same])-1
        hist = Counter(dict(zip(*[map(int,a) for a in np.unique(ends-starts,return_counts=True)])))
        total_hist.update(hist)
        delta = np.diff(t)
        assert np.all(delta[same]>0)
        gap = same & (delta>1)
        hole1 = same & (delta==2)
        gaps += int(gap.sum())
        baduni = np.zeros(len(starts),dtype=bool)
        baduni[rid[:-1][gap]] = True
        firstfall = np.full(len(starts),len(k),dtype=np.int64)
        lastrise = np.full(len(starts),-1,dtype=np.int64)
        fall = np.flatnonzero(same & (c[1:]<c[:-1]))
        rise = np.flatnonzero(same & (c[1:]>c[:-1]))
        np.minimum.at(firstfall,rid[fall],fall)
        np.maximum.at(lastrise,rid[rise],rise)
        baduni |= firstfall < lastrise
        nbaduni += int(baduni.sum())
        adj = same & (delta==1)
        mid = np.flatnonzero(adj[1:] & adj[:-1])+1
        tests += len(mid)+int(hole1.sum())
        nn,dd = c[mid]**2,c[mid-1]*c[mid+1]
        nbadlc += int((nn<dd).sum())+int(hole1.sum())
        if hole1.any():
            pos = int(np.flatnonzero(hole1)[0])
            ratio, qmid = Fraction(0), int(t[pos])+1
        elif len(mid):
            num,den,i0 = int(nn[0]),int(dd[0]),0
            for i,(a,b) in enumerate(zip(nn,dd)):
                a,b = int(a),int(b)
                if a*den < b*num:
                    num,den,i0 = a,b,i
            ratio,pos = Fraction(num,den),int(mid[i0])
            qmid = int(t[pos])
        else:
            ratio = None
        if ratio is not None and (best is None or ratio<best[0]):
            a,b = starts[rid[pos]],ends[rid[pos]]
            alpha = X[perm[pos]].tolist()
            alpha[j] = qmid
            fullrow = dict(zip(map(int,t[a:b]),map(int,c[a:b])))
            best = (ratio,T[j],alpha,fullrow)
        print(" dir",T[j],"rows",len(starts),"interior tests",len(mid)+int(hole1.sum()),
              "gaps",int(gap.sum()),"min",ratio,flush=True)
    print("SUMMARY",name,"row counts by occupied length",dict(sorted(total_hist.items())),
          "positive-neighbor inequalities",tests,"gaps",gaps,
          "failed inequalities",nbadlc,"nonunimodal rows",nbaduni,
          "weakest (ratio,direction,midpoint exponent,full row)",best,flush=True)

for name,extra in (("H",[]),("H*18",[6]),("H*18^2",[6,6]),("H*18*13",[6,0])):
    run(name,[*range(6),*extra])
```
