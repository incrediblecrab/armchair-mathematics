```python
import os, tempfile, itertools, math
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="hive_tangent_", dir=".")).resolve()
src = r'''
import itertools, math
from functools import reduce
from collections import Counter
import numpy as np

def hive(n):
    V = [(i,j) for i in range(n+1) for j in range(n+1-i)]
    I = [p for p in V if min(p)>0 and sum(p)<n]
    ix = {p:k for k,p in enumerate(V)}
    D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
    E, B = {}, []
    for p in V:
        for t,(a,b) in enumerate(D[:3]):
            q = p[0]+a,p[1]+b
            x = tuple(p[k]+D[(t-1)%6][k] for k in (0,1))
            y = tuple(p[k]+D[(t+1)%6][k] for k in (0,1))
            if not all(z in ix for z in (q,x,y)): continue
            E[frozenset((p,q))] = len(B)
            row = [0]*len(V)
            for z,c in [(p,1),(q,1),(x,-1),(y,-1)]: row[ix[z]] = c
            B.append(row)
    B = np.array(B, dtype=np.int64)
    A = B[:,[ix[p] for p in I]]
    H = []
    for p in I:
        e = [E[frozenset((p,(p[0]+a,p[1]+b)))] for a,b in D]
        h = [(e[0],e[3]),(e[2],e[5]),(e[4],e[1])]
        assert np.array_equal(B[h[0][0]]-B[h[0][1]], B[h[1][0]]-B[h[1][1]])
        assert np.array_equal(B[h[0][0]]-B[h[0][1]], B[h[2][0]]-B[h[2][1]])
        H.append(h)
    assert len(B)==3*n*(n-1)//2
    return V,I,B,A,H

def primitive_rows(M):
    M = M[np.any(M!=0,axis=1)]
    M = M//np.gcd.reduce(abs(M),axis=1)[:,None]
    M = M*np.sign(M[np.arange(len(M)),np.argmax(M!=0,axis=1)])[:,None]
    return np.unique(M,axis=0)

def wedge_plan(d,k):
    prev = {t:i for i,t in enumerate(itertools.combinations(range(d),k-1))}
    cur = list(itertools.combinations(range(d),k))
    return [(np.array([prev[t[:j]+t[j+1:]] for t in cur]),
             np.array([t[j] for t in cur]),(-1)**(k-1-j)) for j in range(k)]

def exterior_layers(A):
    d = A.shape[1]
    N = primitive_rows(A)
    W = N
    for k in range(2,d):
        pl = wedge_plan(d,k)
        new = []
        for v in N:
            T = sum(s*W[:,ii]*v[jj] for ii,jj,s in pl)
            new.append(T)
        W = primitive_rows(np.vstack(new))
        yield k,W

def geometry(A):
    d = A.shape[1]
    for k,W in exterior_layers(A):
        if k==d-2:
            pl = wedge_plan(d,d-1)
            neq = np.array([np.any(sum(s*W[:,ii]*v[jj] for ii,jj,s in pl)!=0,axis=1)
                            for v in A]).T
            planes = np.unique(neq,axis=0)
        if k==d-1:
            R = W[:,::-1]*np.array([(-1)**i for i in range(d)])
            assert np.all(np.sum(R@A.T==0,axis=1)>=d-1)
    return np.vstack((R,-R)), planes

def packed(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")

class MoveIndex:
    def __init__(self,A,U):
        self.U = np.array(sorted(set(map(tuple,U))-{(0,)*A.shape[1]}),dtype=np.int64)
        T = -(A@self.U.T)
        self.cap = int(max(T.max(),1))
        self.ok = [[packed(row<=v) for v in range(self.cap+1)] for row in T]
        self.full = (1<<len(self.U))-1
    def allowed(self,l):
        bits = self.full
        for j,k in enumerate(l):
            bits &= self.ok[j][min(k,self.cap)]
            if not bits: break
        return bits
    def vectors(self,bits):
        while bits:
            b = bits&-bits
            yield self.U[b.bit_length()-1]
            bits ^= b

def in_span(r,vec):
    r = r.copy()
    basis = []
    for v in vec:
        w = v.copy()
        for p,b in basis: w = w*b[p]-b*w[p]
        ix = np.flatnonzero(w)
        if len(ix): basis.append((ix[0],w))
    for p,b in basis: r = r*b[p]-b*r[p]
    return not np.any(r)
'''
(work/"tangent.py").write_text(src)
import sys
sys.path.insert(0,str(work))
from tangent import *
V,I,B,A,H = hive(5)
R,P = geometry(A)
U = itertools.chain(itertools.product(range(-2,3),repeat=len(I)),R)
idx = MoveIndex(A,U)
hist = Counter()
for r in R:
    l = (A@r<0).astype(int)
    b = idx.allowed(l)
    m = b.bit_count()
    key = "four" if m>=3 else "in span" if in_span(r,idx.vectors(b)) else "open"
    hist["ray",key] += 1
for l in P:
    b = idx.allowed(l)
    hist["lineality plane","four" if b.bit_count()>=3 else "open"] += 1
print("workspace",work)
print("rank 5: sites, rhombi, oriented fan rays, lineality planes, indexed nonzero moves:",
      len(I),len(A),len(R),len(P),len(idx.U))
print("root certificates before hexagon propagation:",dict(hist))
np.savez_compressed(work/"rank5.npz",R=R,P=P)
```
