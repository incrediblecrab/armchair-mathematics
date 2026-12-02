```python
from math import comb, factorial
from fractions import Fraction
from functools import lru_cache
import numpy as np
import sympy as sp

def prefixes(r):
    R = r-1
    h = R//2
    B = 128
    assert factorial(R+4) < 1 << B
    groups = [[] for _ in range(5)]
    def walk(d,e,D,T):
        if len(d) == R:
            groups[e].append((d,T))
            return
        for a in range(1,6-e):
            U,V = [0]*a,[0]*a
            u = v = 0
            for j in range(len(T)):
                w = factorial(a)*comb(j+a-1,a-1)
                u += w*T[j]
                v += w*(T[j]+((D[-1]-D[j]) << B))
                U.append(u); V.append(v)
            walk(d+(a,),e+a-1,U,V)
    for a in range(1,6):
        T = [0]*a+[factorial(a)]
        walk((a,),a-1,T,T)
    out = []
    for group in groups:
        A = np.array([[[(v >> (B*i)) & ((1 << B)-1) for i in range(h+1)]
                       for v in T] for _,T in group], dtype=object)
        out.append(([d for d,_ in group], A, A.astype(float)))
    assert sum(len(ds) for ds,_,_ in out) == comb(r+3,4)
    return out

@lru_cache(None)
def weights(L,e,a,b):
    if a == b:
        return np.array([[comb(a-e+j-1,j) for j in range(L+1)]], dtype=object)
    W = [[0]*(L+1) for _ in range(L+1)]
    prod = [1]
    for j in range(L+1):
        f = factorial(L)//factorial(j)
        for k,v in enumerate(prod):
            if b is None:
                W[k][j] = v*f
            else:
                for l in range(L-j+1):
                    W[k+l][j] += v*f*comb(L-j,l)
        A = a-e+j
        B = 1 if b is None else b-e+j
        prod = [A*x+B*y for x,y in zip(prod+[0],[0]+prod)]
    return np.array(W, dtype=object)

def dyad(a,b):
    assert 0 < a < b
    u,v = a**.65*b**.35, a**.35*b**.65
    d = 1
    while int(u*d)+1 >= v*d:
        d *= 2
    return Fraction(int(u*d)+1,d)

def propose(C):
    def roots(j):
        y = np.roots(C[j,::-1])
        assert max(abs(y.imag)) < 1e-8 and max(y.real) < 0
        return np.sort(-y.real)
    rr = roots(0)
    lo,hi = rr[:-1].copy(),rr[1:].copy()
    il,ih = np.zeros(len(lo),int),np.zeros(len(lo),int)
    for _ in range(120):
        if np.any(lo >= hi):
            i = int(np.argmax(lo/hi))
            return None,(i,int(il[i]),int(ih[i]),dyad(hi[i],lo[i]))
        pts = tuple(dyad(a,b) for a,b in zip(lo,hi))
        passed = True
        for i,p in enumerate(pts,1):
            v = np.array([(-float(p))**k for k in range(C.shape[1])])
            ev = (-1)**i*np.einsum('ij,j->i',C,v)
            if ev.min() <= 0:
                passed = False
                ix = int(np.argmin(ev/np.einsum('ij,j->i',C,abs(v))))
                rr = roots(ix)
                use = rr[:-1] > lo
                lo[use],il[use] = rr[:-1][use],ix
                use = rr[1:] < hi
                hi[use],ih[use] = rr[1:][use],ix
        if passed: return pts,None
    raise ArithmeticError("proposal loop")

def sweep(r):
    R = r-1
    h = R//2
    G = prefixes(r)
    @lru_cache(maxsize=180)
    def signed(e,p):
        v = [(-p.numerator)**i*p.denominator**(h-i) for i in range(h+1)]
        return G[e][1] @ np.array(v,dtype=object)
    def check(a,b,certify):
        es = range(min(4,a-2)+1)
        C = []
        for e in es:
            w = weights(R+e,e,a,b).astype(float)
            w /= w.max(axis=1)[:,None]
            c = (w @ G[e][2]).reshape(-1,h+1)
            C.append(c/c.max(axis=1)[:,None])
        pts,conflict = propose(np.concatenate(C))
        if pts is not None:
            if certify:
                for i,p in enumerate(pts,1):
                    for e in es:
                        ev = signed(e,p) @ weights(R+e,e,a,b).T
                        assert ev.max() < 0 if i%2 else ev.min() > 0
            return pts,None
        if a != b: return None,None
        i,j,k,t = conflict
        x = sp.Symbol("t")
        records = []
        for idx in (j,k):
            for e in es:
                ds,A,_ = G[e]
                if idx < len(ds): break
                idx -= len(ds)
            c = (weights(R+e,e,a,b) @ A[idx])[0]
            P = sp.Poly.from_list([(-1)**v*int(c[v]) for v in range(h,-1,-1)],x)
            P = P.primitive()[1]
            p = sp.Rational(t.numerator,t.denominator)
            assert P.eval(p) != 0
            counts = int(P.count_roots(0,p)),int(P.count_roots(0,sp.oo))
            records.append(([(v+1,n) for v,n in enumerate(ds[idx]) if n!=1],a-e,counts))
        assert records[0][-1][0] <= i and records[1][-1][0] >= i+2
        assert records[0][-1][1] == records[1][-1][1] == h
        return None,(a,i+1,str(t),records)

    for q in (6,8,12,16,20,24,32,48,96,384,10000):
        _,bad = check(q,q,False)
        if bad:
            print("r",r,"exact fixed-size obstruction (q,slot,t,witnesses)",bad,flush=True)
            return
    bins = []
    def cover(a,b):
        pts,bad = check(a,b,True)
        if pts:
            bins.append((a,b,tuple(map(str,pts))))
            return None
        if bad: return bad
        assert a != b and a < 100000
        c = 2*a-1 if b is None else min(b-1,max(a,2*a*b//(a+b)))
        return cover(a,c) or cover(c+1,b)
    for a,b in [(i,i) for i in range(2,6)]+[(6,None)]:
        bad = cover(a,b)
        if bad:
            print("r",r,"exact fixed-size obstruction (q,slot,t,witnesses)",bad,flush=True)
            return
    print("r",r,"all ground sizes certified;",len(bins),"bins",
          [(a,b) for a,b,_ in bins],"tail separators",bins[-1][2],flush=True)

for r in (15,16,17):
    sweep(r)
```
