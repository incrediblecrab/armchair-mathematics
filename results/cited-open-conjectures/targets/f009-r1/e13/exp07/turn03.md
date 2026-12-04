```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from math import gcd, lcm, comb
import sympy as sp
import numpy as np

def rot(w,k):
    return ((w << k) | (w >> (7-k))) & 127
def rep(w):
    return min(rot(w,k) for k in range(7))
def rev(w):
    return sum(((w>>i)&1) << (-i % 7) for i in range(7))
def bits(w,n):
    return [(w>>i)&1 for i in range(n)]

# In (x,q), q=(1+z/H)/2, P is an 8-cube with some vertices removed.
# For a linear form, choose its minimizing cube corner and write its
# increase from there as c.d with c>=0 and d the coordinate distances.
# If the corner is absent, normalize the positive minimum to 1.
# An allowed neighbor forces c_i>=1. Constraints on the remaining
# coefficients come only from allowed words differing within J.
@lru_cache(None)
def cut_vertices(k, allowed):
    if not k:
        return [()]
    constraints = [(bits(1<<j,k),0) for j in range(k)]
    constraints += [(bits(u,k),1) for u in allowed
                    if not any(v!=u and v&u==v for v in allowed)]
    sol=set()
    for tight in combinations(constraints,k):
        A=sp.Matrix([a for a,b in tight])
        if not A.det(): continue
        x=tuple(A.inv()*sp.Matrix([b for a,b in tight]))
        if all(sum(t*v for t,v in zip(a,x))>=b for a,b in constraints):
            sol.add(x)
    assert sol
    return sorted(sol)

def cuts(missing):
    allowed=set(range(256))-missing
    result=set()
    for w in missing:
        J=[i for i in range(8) if w^(1<<i) in missing]
        sub=tuple(u for u in range(1,1<<len(J))
                  if w^sum(((u>>j)&1)<<i for j,i in enumerate(J)) in allowed)
        for sol in cut_vertices(len(J),sub):
            c=[sp.Integer(1)]*8
            for i,v in zip(J,sol): c[i]=v
            b=lcm(*(int(v.q) for v in c))
            c=[int(v*b) for v in c]
            a=[(-v if w>>i&1 else v) for i,v in enumerate(c)]
            const=sum(v for i,v in enumerate(c) if w>>i&1)-b
            result.add(tuple(a+[const]))
    return sorted(result)

def fibers(F,m,K,interior):
    # w=z/H satisfies 2*a_x.x + a_q*w + (2*const+a_q)*m >= 0.
    # L,U are K times the exact vertical endpoints before scaling by H.
    axis=range(int(interior),m+1-int(interior))
    X=np.array(list(product(axis,repeat=7)),dtype=np.int64).reshape(-1,7)
    L=np.full(len(X),-K*m,dtype=np.int64)
    U=-L.copy()
    valid=np.ones(len(X),dtype=bool)
    for row in F:
        a=np.array(row[:7]); q,c=row[7:]
        B=2*(X@a)+(2*c+q)*m
        if q>0: L=np.maximum(L,-B*(K//q))
        elif q<0: U=np.minimum(U,B*(K//(-q)))
        else: valid &= B >= int(interior)
    valid &= (L<U if interior else L<=U)
    return Counter(zip(map(int,L[valid]),map(int,U[valid])))

def count(hist,H,K,interior):
    if interior:
        return sum(n*(-((-H*u)//K)-(H*l)//K-1) for (l,u),n in hist.items())
    return sum(n*((H*u)//K+((-H*l)//K)+1) for (l,u),n in hist.items())

def conv(a,b):
    return list(map(int,np.convolve(a,b)))

S=conv([1,11,11,1],[comb(4,j) for j in range(5)])+[0]
den=[(-1)**j*comb(9,j) for j in range(10)]
for omit in [(13,23,29),(13,29),(13,23),(13,)]:
    A={w for w in range(128) if rep(w) not in omit}
    assert all(w in A for w in range(128) if w==rev(w))
    missing={128+w for w in range(128) if w not in A}|{rev(w) for w in range(128) if w not in A}
    F=cuts(missing)
    K=lcm(1,*(abs(f[7]) for f in F if f[7]))
    C=[fibers(F,m,K,False) for m in range(5)]
    I=[Counter()]+[fibers(F,m,K,True) for m in range(1,5)]
    def calc(H):
        N=[count(h,H,K,False) for h in C]
        T=[count(h,H,K,True) for h in I]
        low=conv(N,den)[:5]
        high=conv(T,den)[:5]
        D=low+high[4:0:-1]  # D_i = [t^(9-i)] (1-t)^9 sum L_interior(m)t^m
        R=conv([1]*7,[1,4*H-1])+[0]
        M=[]
        for d,r,s in zip(D,R,S):
            nums=(d+6*r+7*s,d+6*r-7*s,2*(d-r))
            assert all(x%14==0 for x in nums)
            M.append(tuple(x//14 for x in nums))
        return N,T,D,R,np.array(M)
    N,T,D,R,M=calc(1)
    print("omitted top necklaces",omit,"corner cuts",len(F),"endpoint modulus",K)
    print("H=1 closed/interior m=0..4",N,T)
    print("H=1 D,R,S",D,R,S)
    print("H=1 sign mult",M[:,1].tolist())
    # Endpoints scale with H, so all multiplicities are affine in H
    # on each residue class mod K; these two evaluations suffice.
    base=np.array([calc(h)[4] for h in range(1,K+1)])
    increments=np.array([calc(h+K)[4] for h in range(1,K+1)])-base
    print("minimum base and step for (trivial,sign,each 2D) over all degrees/residues:",
          base.min(axis=(0,1)).tolist(),increments.min(axis=(0,1)).tolist())
    print("degree 2..6 sign minimum base/step by degree:",
          base[:,2:7,1].min(axis=0).tolist(),increments[:,2:7,1].min(axis=0).tolist(),flush=True)
```
