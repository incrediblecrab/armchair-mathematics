```python
from math import comb
from functools import lru_cache
import numpy as np
import sympy as sp
from time import monotonic

def direct_gamma(k, s, p):
    # Direct Gaussian-binomial incidence matrices, independent of the
    # shifted triangular transform used in the full-integer run.
    N, R = k-2, k+11
    Q = np.zeros((N+1,N+1),dtype=np.int64)
    Q[0,0]=1
    for n in range(1,N+1):
        for m in range(n+1):
            Q[n,m]=(int(Q[n-1,m])*pow(2,m,p)+(int(Q[n-1,m-1]) if m else 0))%p
    n,m = np.ogrid[:N+1,:N+1]
    pw=np.array([pow(2,i,p) for i in range(16*(k+12))],dtype=np.int64)
    @lru_cache(None)
    def weight(v,ce):
        ex=v*(n-m)+ce*(m+v)
        return (Q*pw[np.maximum(ex,0)])%p
    ty=[(0,0),(0,1),(1,0),(2,0)]
    polys={}
    for u in range(1,12):
        for c,tag in ty:
            lower=np.zeros((N+1,R+1),dtype=np.int64)
            if c==2: lower[:,1:3]=s-1
            elif tag: lower[:,1]=-1
            else: lower[:,0]=1
            for v in range(1,u+1):
                base=1 if v==u else comb(12 if u==11 else u,v)
                for e,btag in ty:
                    if e>c or (btag and not (tag or c==2)): continue
                    if (v,e,btag)==(u,c,tag): continue
                    fac=base*(3 if (c,e)==(2,1) else 1)*(s if btag and c==2 else 1)
                    lower += ((weight(v,c-e) @ polys[v,e,btag])%p)*fac
            f=np.zeros_like(lower)
            W=weight(u,0)
            for i in range(N+1):
                r=u+i+c+tag
                h=(lower[i,:r+1]+W[i,:i] @ f[:i,:r+1])%p
                diff=-h
                diff[1:]+=h[:0:-1]
                row=diff.cumsum()%p
                assert np.array_equal(row,row[::-1])
                f[i,:r+1]=row
                if (u,i,c)==(11,N,2):
                    H=((-1)**r*(row+h[::-1])%p).tolist()
                    assert H.pop()==0 and H==H[::-1]
            polys[u,c,tag]=f
    d=len(H)-1
    g=[]
    for j in range(d//2+1):
        g.append(H[j])
        for i in range(d-2*j+1): H[i+j]=(H[i+j]-g[-1]*comb(d-2*j,i))%p
    assert not any(H)
    return g

p=1000003
A2=[184481792,524239672499,48702321051812,734981030862045,2551485024676649,1915058911216827,147518033999872]
B2=[46137344,171588937739,17650246555700,282613697453701,1018280319283961,778484068135011,59680413851648]
for s in (2,3):
    assert direct_gamma(2,s,p)==[(a+(s-2)*b)%p for a,b in zip(A2,B2)]
tic=monotonic()
A=direct_gamma(192,2,p)
C=direct_gamma(192,3,p)
B=[(c-a)%p for a,c in zip(A,C)]
x=sp.Symbol("x")
pa,pb=(sp.Poly.from_list(g[::-1],x,modulus=p) for g in (A,B))
print("prime",p,"degree(A), degree(B), degree(gcd(A,B)):",pa.degree(),pb.degree(),sp.gcd(pa,pb).degree())
print("degrees of endpoint squarefree defects:",*[sp.gcd(f,f.diff()).degree() for f in (pa,pb)])
print("A0,B0,A101,B101 mod prime:",A[0],B[0],A[-1],B[-1],"seconds",round(monotonic()-tic,2))
```
