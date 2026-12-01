```python
import tempfile, pathlib, sys
work = pathlib.Path(tempfile.mkdtemp(prefix="rank3_dual_"))
src = r'''
from math import comb, gcd, lcm, sqrt, log2, floor
from fractions import Fraction
from collections import Counter
import numpy as np

SHIFT = 512
BASE = 1 << SHIFT
MASK = BASE - 1

class Node:
    # Each flat of type i and rank d_i+u restricts to N_i plus u coloops.
    # rows[i][u] counts these flats; aug[i][u] is their augmented gamma packed at BASE.
    def __init__(self, parent=None, m=None, save=False):
        self.save = save
        self.snap = {}
        if parent is None:
            self.rank, self.off, self.aug, self.rows = 0, [], [], []
        else:
            self.rank = parent.rank + m - 1
            self.off, self.aug = parent.off[:], parent.aug[:]
            self.rows = [row[:max(0,self.rank-k)] for k,row in zip(parent.off,parent.snap[m])]
        self.off.append(self.rank)
        self.own = []
        self.aug.append(self.own)
        self.rows.append((1,))
        self.t = -1

    def through(self, t):
        assert t >= self.t
        while self.t < t:
            self.t += 1
            if self.t:
                self.rows = [tuple(a+b for a,b in zip((0,)+v,v+(0,))) if v else ()
                             for v in self.rows]
            if self.save:
                self.snap[self.t] = self.rows[:]
            rank = self.rank + self.t
            y = [0]*rank
            for k, aug, row in zip(self.off,self.aug,self.rows):
                for u,v in enumerate(row[:max(0,rank-k)]):
                    if v:
                        y[k+u] += v*aug[u]
            # H_r = y_(r-1) - H_(r-1) - z H_(r-2), H_0=H_(-1)=0.
            # Here y_j sums augmented gamma polynomials over rank-j flats.
            h = [0]
            prev = 0
            for v in y:
                new = v-h[-1]-(prev<<SHIFT)
                prev = h[-1]
                h.append(new)
            self.own.append(h[-1]+(prev<<SHIFT) if rank else 1)
            self.h = h
        return self.h

def histogram(n,a,b):
    q,s = b-a,n-b
    c = Counter()
    for ij,v in [((a,b),1),((1,b),q),((a,a+1),s),((1,a+1),s),
                 ((1,2),2*q*s+s*(s-1))]:
        c[ij] += v
    return c

def unpack(v,d):
    coeff = []
    for _ in range(d+1):
        a = v & MASK
        if a >= BASE//2:
            a -= BASE
        coeff.append(a)
        v = (v-a)>>SHIFT
    assert v == 0
    return tuple(coeff)

class Sweep:
    def __init__(self,N):
        self.N = N
        self.empty = Node(save=True)
        self.empty.through(N)
        self.one, self.two = {}, {}
        for m in range(1,N-1):
            u = Node(self.empty,m,True)
            u.through(N-m)
            self.one[m] = u

    def weights(self,n):
        scale = n*(n-1)*lcm(*range(1,n+1))**2
        W, nested = {}, {}
        for b in range(2,n):
            for a in range(1,b):
                m,k = n-b,b-a
                if (m,k) not in self.two:
                    self.two[m,k] = Node(self.one[m],k)
                h = self.two[m,k].through(a)
                nested[a,b] = tuple(h[5:n-2])
                c = histogram(n,a,b)
                diag = c.pop((a,b))
                row = [v*scale for v in nested[a,b]]
                for key,mult in c.items():
                    row = [v-mult*w for v,w in zip(row,W[key])]
                row = [divmod(v,diag) for v in row]
                assert all(rem==0 for _,rem in row)
                W[a,b] = tuple(v for v,_ in row)
        return scale,W,nested

def primitive(v):
    g = gcd(*v)
    return tuple(a//g for a in v) if g else v

def sign_at(p,t):
    a,b = t.numerator,t.denominator
    v, power = p[-1],1
    for c in p[-2::-1]:
        power *= b
        v = c*power-a*v
    return (v>0)-(v<0)

def rough(p):
    z = np.roots([float(v/max(p)) for v in reversed(p)])
    if any(v.real>=0 or abs(v.imag)>1.e-6*abs(v.real) for v in z):
        return None
    return sorted(-v.real for v in z)

def rational_between(lo,hi):
    mid = sqrt(lo*hi)
    unit = Fraction(2)**(floor(log2(mid))-3)
    v = round(mid/float(unit))*unit
    if not lo < float(v) < hi:
        v = Fraction(float(mid))
    return v

def certify(polys):
    polys = list(dict.fromkeys(primitive(p) for p in polys if any(p)))
    if not polys:
        return None,'all zero'
    if any(p[0]<=0 or p[-1]<=0 for p in polys):
        return None,'endpoint'
    root = rough(polys[0])
    if root is None:
        return None,'root proposal'
    lo,hi = root[:-1],root[1:]
    def propose():
        return tuple(rational_between(a,b) for a,b in zip(lo,hi))
    sep = propose()
    def passes(p):
        return all(sign_at(p,t)==(-1)**i for i,t in enumerate(sep,1))
    for p in polys:
        if not passes(p):
            root = rough(p)
            if root is None:
                return None,'root proposal'
            lo = [max(u,v) for u,v in zip(lo,root[:-1])]
            hi = [min(u,v) for u,v in zip(hi,root[1:])]
            if any(u>=v for u,v in zip(lo,hi)):
                return None,'disjoint proposed gaps'
            sep = propose()
    if not all(passes(p) for p in polys):
        roots = [rough(p) for p in polys]
        if any(v is None for v in roots):
            return None,'root proposal'
        lo = list(map(max,zip(*(v[:-1] for v in roots))))
        hi = list(map(min,zip(*(v[1:] for v in roots))))
        if any(u>=v for u,v in zip(lo,hi)):
            return None,'disjoint proposed gaps'
        sep = propose()
        if not all(passes(p) for p in polys):
            return None,'uncertified'
    return sep,'certified'
'''
(work/"dual3.py").write_text(src)
sys.path.insert(0,str(work))
from dual3 import *
import time
print("module:",work,flush=True)
start=time.monotonic()
s=Sweep(20)
for n in range(8,21):
    D,W,H=s.weights(n)
    counts=Counter()
    for r in range(5,n-2):
        ps=[unpack(row[r-5],(r-1)//2) for row in W.values()]
        sep,status=certify(ps)
        counts[status]+=1
        if n==8:
            print("n=8 r=5, W rows (a,b):",
                  {k:tuple(str(Fraction(v,D)) for v in p) for k,p in zip(W,ps)})
        if n in (8,14,20) and (r==5 or r==n-3):
            print("test",n,r,status,sep,"nested(2,n-2)",
                  unpack(H[2,n-2][r-5],(r-1)//2))
    print("n",n,dict(counts),"seconds",round(time.monotonic()-start,2),flush=True)
```
