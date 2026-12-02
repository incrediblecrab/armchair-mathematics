```python
from fractions import Fraction as F
from math import comb, factorial, gcd, lcm
from functools import reduce
import numpy as np
import sympy as sp

# Restrict to flags of ONE matroid per (r,q): N = U_{1,2}^4 + U_{1,s},
# s=r-1+q-8. A marked step finishes one pair; every other prefix step
# takes a singleton from the large class. The last block has size q-4.
def rows(r):
    R=r-1
    h=R//2
    B=128
    assert factorial(R+4)<1<<B
    labels=[]
    arrays=[]
    def visit(i,P,D,T):
        if i==R:
            labels.append(P)
            arrays.append([[(w>>(B*k))&((1<<B)-1) for k in range(h+1)] for w in T])
            return
        for a in (1,2):
            new=len(P)+a-1
            if new>4 or new+R-i-1<4: continue
            U,V=[0]*a,[0]*a
            u=v=0
            for j in range(len(T)):
                w=factorial(a)*comb(j+a-1,a-1)
                u+=w*T[j]
                v+=w*(T[j]+((D[-1]-D[j])<<B))
                U.append(u); V.append(v)
            visit(i+1,P+((i+1,) if a==2 else ()),U,V)
    for a in (1,2):
        T=[0]*a+[factorial(a)]
        visit(1,(1,) if a==2 else (),T,T)
    assert len(labels)==comb(R,4)
    return labels,np.asarray(arrays,dtype=float)

def simple_between(a,b):
    d=1
    while int(a*d)+1>=b*d: d*=2
    return F(int(a*d)+1,d)

# Independent exact reconstruction by the specified decreasing-run
# inclusion-exclusion. U is the set of free cuts, S\U the extra stable
# marks, each weighted -z. Between successive cuts there are ell possible
# extra positions, with binom(ell+1-v,v) stable choices of size v.
def from_runs(d):
    r=len(d); h=(r-1)//2
    D={0:[F(1)]+[F(0)]*h}
    for j in [*range(1,r-1),r]:
        c=[F(0)]*(h+1)
        for k,b in D.items():
            if k and j-k<2: continue
            mass=d[k]; p=F(1)
            for a in d[k+1:j]:
                mass+=a
                p*=F(a,mass)
            ell=max(0,j-k-2-int(k!=0))
            cut=int(j<r)
            for v in range((ell+1)//2+1):
                scale=p*(-1)**v*comb(ell+1-v,v)
                for i in range(h+1-v-cut):
                    c[i+v+cut]+=scale*b[i]
        D[j]=c
    den=lcm(*(x.denominator for x in c))
    a=[int(x*den) for x in c]
    g=reduce(gcd,a)
    return [x//g for x in a]

t=sp.Symbol("t")
def variations(c,b):
    p=sp.Poly.from_list([(-1)**i*c[i] for i in reversed(range(len(c)))],t)
    seq=p.sturm()
    def V(y):
        vals=[g.LC() if y==sp.oo else g.eval(y) for g in seq]
        signs=[v>0 for v in vals if v]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    u=sp.Rational(b.numerator,b.denominator)
    assert p.eval(u)!=0
    return tuple(map(V,(0,u,sp.oo)))

for r in range(18,25):
    R=r-1; h=R//2; L=R+4
    labels,A=rows(r)
    for q in (6,24,96,1024,8,12,16,32):
        m=q-4
        w=np.array([comb(m+j-1,j)/comb(m+L-1,L) for j in range(L+1)])
        C=w@A
        roots=np.array([np.roots(c[::-1]) for c in C])
        assert np.max(abs(roots.imag))<1e-8 and np.max(roots.real)<0
        rr=np.sort(-roots.real,axis=1)
        lo=rr[:,:-1].max(axis=0); hi=rr[:,1:].min(axis=0)
        i=int(np.argmax(lo/hi))
        if lo[i]<=hi[i]: continue
        b=simple_between(hi[i],lo[i])
        rec=[]
        for idx in (int(np.argmax(rr[:,i])),int(np.argmin(rr[:,i+1]))):
            P=labels[idx]
            c=from_runs([1+int(j in P) for j in range(1,r)]+[m])
            # Cross-check independently calculated coefficients up to scale.
            assert np.allclose(np.array(c,float)/c[-1],C[idx]/C[idx,-1],rtol=1e-13,atol=0)
            v=variations(c,b)
            rec.append((P,v))
        assert [x[1][0]-x[1][1] for x in rec]==[i,i+2]
        assert all(v[0]-v[2]==h for _,v in rec)
        print("r",r,"q",q,"s",r-1+q-8,"slot",i+1,"t",str(b),
              "double positions and exact Sturm variations",rec,flush=True)
        break
    else:
        print("r",r,"no four-pair conflict found at sampled q",flush=True)
```
