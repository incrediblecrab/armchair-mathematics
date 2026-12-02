```python
from math import comb, factorial, gcd
from fractions import Fraction
from functools import cache, reduce
from collections import Counter
import numpy as np

# Group only flags that actually occur together: omit ranks 1,3,5,...
# within the prefix. In each rank-two interval the first-block choices
# are exactly the parallel classes of a partition of the combined mass.
# Choices in disjoint intervals are independent Cartesian factors.
B = 160
mask = (1 << B)-1

@cache
def parts(n,lo=1):
    if not n:
        return ((),)
    return tuple((a,)+p for a in range(lo,n+1) for p in parts(n-a,a))

@cache
def choices(e):
    s=2+e
    out=[]
    for p in parts(s):
        if len(p)<2: continue
        c=Counter(p)
        g=reduce(gcd,c.values())
        out.append(tuple((a,s-a,v//g) for a,v in c.items()))
    return out

@cache
def factors(a,L):
    return [factorial(a)*comb(j+a-1,a-1) for j in range(L+1)]

def child(D,T,a):
    U,V=[0]*a,[0]*a
    u=v=0
    for j,w in enumerate(factors(a,len(T)-1)):
        u+=w*T[j]
        v+=w*(T[j]+((D[-1]-D[j])<<B))
        U.append(u); V.append(v)
    return U,V

def coarsen(r):
    R=r-1
    assert factorial(R+4)*6**4 < 1<<B
    G=[[] for _ in range(5)]
    def walk(k,e,D,T):
        if k==R:
            G[e].append(T)
            return
        if k+1==R:
            for a in range(1,6-e):
                U,V=child(D,T,a)
                walk(R,e+a-1,U,V)
            return
        for f in range(5-e):
            both={}
            for opt in choices(f):
                for a,b,w in opt:
                    if a in both: continue
                    if k:
                        U,V=child(D,T,a)
                    else:
                        U=V=[0]*a+[factorial(a)]
                    both[a]=child(U,V,b)
                if len(opt)==1:
                    U,V=both[opt[0][0]]
                else:
                    U=[sum(w*both[a][0][j] for a,b,w in opt)
                       for j in range(len(both[opt[0][0]][0]))]
                    V=[sum(w*both[a][1][j] for a,b,w in opt) for j in range(len(U))]
                walk(k+2,e+f,U,V)
    walk(0,0,None,None)
    return G

def dyad(a,b):
    low=a**.65*b**.35; high=a**.35*b**.65
    d=1
    while int(low*d)+1>=high*d: d*=2
    return Fraction(int(low*d)+1,d)

def propose(C):
    def roots(j):
        rr=np.roots(C[j,::-1])
        assert max(abs(rr.imag))<1e-8 and max(rr.real)<0
        return np.sort(-rr.real)
    rr=roots(0); lo=rr[:-1].copy(); hi=rr[1:].copy()
    for _ in range(100):
        if any(lo>=hi): return None
        pts=tuple(dyad(a,b) for a,b in zip(lo,hi))
        ok=True
        for i,p in enumerate(pts,1):
            v=np.array([(-float(p))**k for k in range(C.shape[1])])
            y=(-1)**i*np.einsum('ij,j->i',C,v)
            if min(y)<=0:
                ok=False
                rr=roots(np.argmin(y/np.einsum('ij,j->i',C,abs(v))))
                lo=np.maximum(lo,rr[:-1]); hi=np.minimum(hi,rr[1:])
        if ok: return pts
    raise ArithmeticError("proposal loop")

def sweep(r):
    R=r-1; h=R//2
    packed=coarsen(r)
    # Unpack only one excess group at a time; retain integer data in
    # packed form. Exact finite-size and limit evaluations need just
    # one dot product per profile, independently of the separators.
    Q=(6,8,12,24,64,None)
    allC=[[] for q in Q]; exact=[[] for q in Q]
    for e,group in enumerate(packed):
        L=R+e
        T=np.asarray(group,dtype=object)
        for k,q in enumerate(Q):
            if q is None:
                rows=T[:,-1]
                cc=[[(int(v)>>(B*i))&mask for i in range(h+1)] for v in rows]
            else:
                w=[comb(q-e+j-1,j) for j in range(L+1)]
                if factorial(L)*6**4*sum(w) < 1<<B:
                    rows=T @ np.array(w,dtype=object)
                    cc=[[(int(v)>>(B*i))&mask for i in range(h+1)] for v in rows]
                else:
                    cc=[[sum(wj*((v>>(B*i))&mask) for wj,v in zip(w,row))
                         for i in range(h+1)] for row in group]
            cc=np.asarray(cc,dtype=object)
            exact[k].append(cc)
            A=cc.astype(float)
            allC[k].append(A/A.max(axis=1)[:,None])
    result=[]
    for k,q in enumerate(Q):
        pts=propose(np.concatenate(allC[k]))
        if pts is None:
            result.append((q,"no common separator proposed"))
            continue
        E=np.concatenate(exact[k])
        assert min(E[:,0])>0 and min(E[:,-1])>0
        for i,p in enumerate(pts,1):
            v=np.array([(-p.numerator)**j*p.denominator**(h-j) for j in range(h+1)],
                       dtype=object)
            assert ((-1)**i*(E@v)).min()>0
        result.append((q,"certified"))
    print("r",r,"coarse types by excess",list(map(len,packed)),
          "fixed-q paired-flag results",result,flush=True)

for r in (18,20,21,22,23,24):
    sweep(r)
```
