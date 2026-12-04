```python
from itertools import product, combinations
from collections import Counter
from math import comb, factorial, lcm, prod
import sympy as sp
import numpy as np

def B2(x): return x*(x-1)//2
def B3(x): return x*(x-1)*(x-2)//6

def run(m,A):
    n=2**m
    k=(n-2)//2
    W=[comb(m,h) for h in range(1,m+1)]
    ordered=Counter()
    for i in range(m+1):
        for j in range(m-i+1):
            for u in range(m-i-j+1):
                v=m-i-j-u
                t=tuple(sorted((u+v,j+v,j+u)))
                if t[0]:
                    ordered[t]+=factorial(m)//prod(factorial(x) for x in (i,j,u,v))
    T=sorted(ordered)
    M=np.array([[t.count(h) for t in T] for h in range(1,m+1)],dtype=np.int64)
    P=np.array([ordered[t]*n//24 for t in T])
    N=np.array([n*w//2 for w in W])
    I=(2*M*P)//N[:,None]
    assert np.array_equal(I*N[:,None],2*M*P) and all(I.sum(axis=1)==k)
    assert 4*sum(P)==comb(n,3)
    # Vertices of {y>=0 : M y <= W}, for the point-to-top interval.
    MS=sp.Matrix(M.tolist())
    Y={(1,(0,)*len(T))}
    for z in range(1,m+1):
        for J in combinations(range(len(T)),z):
            MJ=MS[:,list(J)]
            for R in combinations(range(m),z):
                B=MJ[list(R),:]
                if not B.det(): continue
                x=B.inv()*sp.Matrix([W[i] for i in R])
                if min(x)<0 or any(v>w for v,w in zip(MJ*x,W)): continue
                d=lcm(*(int(v.q) for v in x))
                y=[0]*len(T)
                for j,v in zip(J,x): y[j]=int(d*v)
                Y.add((d,tuple(y)))
    # All deficits p_T - sum_{h in T} b_h are nonnegative.
    # Drop a dual vertex only if another dominates it coordinatewise.
    Y=[(d,y) for d,y in Y if not any((d,y)!=(f,z) and
           all(v*f<=u*d for v,u in zip(y,z)) for f,z in Y)]
    den=np.array([d for d,y in Y])
    num=np.array([y for d,y in Y]).T.copy()
    cap=4*A//n
    print("m,A,plane cap,types,multiplicities,undominated dual vertices:",
          m,A,cap,T,P.tolist(),len(Y),flush=True)

    def tree_bound(b):
        par=list(range(n))
        def root(i):
            while par[i]!=i: i=par[i]
            return i
        s=0
        for u in sorted(range(1,n),key=lambda u:-b[u.bit_count()-1]):
            for x in range(n):
                i,j=root(x),root(x^u)
                if i!=j:
                    par[i]=j
                    s+=b[u.bit_count()-1]
        return int(s)

    counts=Counter()
    mins={}
    def note(name,good,q,a,b,p,v):
        ids=np.flatnonzero(good)
        if not len(ids): return
        i=ids[q[ids].argmin()]
        rec=(int(q[i]),int(a),b,tuple(map(int,p[i])),int(v[i]))
        if name not in mins or rec<mins[name]: mins[name]=rec

    for b in product(range(cap//2+1),repeat=m):
        bvec=np.array(b)
        bs=bvec@M
        floor=np.maximum(bs,[2*max(b[h-1] for h in t) for t in T])
        if max(floor)>cap: continue
        base=sum(x*w for x,w in zip(b,W))
        if base>A: continue
        tb=tree_bound(b)
        rad=cap-floor+1
        size=prod(map(int,rad))
        lv=3*(N@(bvec**2))
        lq=N@B2(bvec)
        for start in range(0,size,8192):
            ix=np.arange(start,min(start+8192,size),dtype=np.int64)
            p=np.empty((len(ix),len(T)),dtype=np.int64)
            for j in range(len(T)):
                p[:,j]=floor[j]+ix%rad[j]
                ix=ix//rad[j]
            inc=p@I.T
            low=np.maximum((n//4)*p.max(axis=1),n*max(b)//2)
            low=np.maximum(low,(inc-(k-1)*bvec).max(axis=1))
            keep=low<=A
            if not keep.any(): continue
            p,inc,low=p[keep],inc[keep],low[keep]
            low=np.maximum(low,base+(((p-bs)@num+den-1)//den).max(axis=1))
            keep=low<=A
            if not keep.any(): continue
            p,inc,low=p[keep],inc[keep],low[keep]
            cv=(p**3)@P+(2*(k-1)*(bvec**3)-3*inc*bvec**2)@N
            cq=B3(p)@P+((2*k-3-inc)*B2(bvec)+2*(k-1)*B3(bvec))@N
            for a in range(int(low.min()),A+1):
                v=a**3-lv*a-cv
                q=B3(a-1)-lq*a-cq
                good=(low<=a)&(v>0)
                counts["big_nef"]+=int(good.sum())
                counts["negative"]+=int((good&(q<0)).sum())
                counts["zero"]+=int((good&(q==0)).sum())
                if max(b):
                    note("nonzero_line",good,q,a,b,p,v)
                if a<tb:
                    counts["tree_excluded"]+=int(good.sum())
                    note("tree_excluded",good,q,a,b,p,v)
                    if max(b)>=2: note("tree_excluded_nonunit",good,q,a,b,p,v)
    print("all integral Hamming-type classes with a<=A:",dict(counts),flush=True)
    print("minima (Q,a,b,p,V):",mins,flush=True)

run(4,32)
run(5,32)
```
