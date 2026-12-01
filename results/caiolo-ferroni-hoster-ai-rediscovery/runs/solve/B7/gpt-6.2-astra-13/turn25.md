```python
from math import comb,factorial,prod
from itertools import product
from functools import cache
import numpy as np,time
@cache
def Z(k):return tuple((-1)**i*comb(k-i,i) for i in range(1+k//2))
def flag(s):
    r=len(s)-1;G=[[1]];D=[1]*(r+1)
    for j in range(1,r+1):
        for i in range(j):D[i]*=comb(s[j]-s[i]-1,s[j]-s[j-1]-1)
        p=[D[0]*z for z in Z(j-1)]
        for i in range(1,j-1):
            m=comb(s[j],s[i])*D[i]
            for k,v in enumerate(Z(j-i-2)):
                for l,f in enumerate(G[i]):p[k+l+1]+=m*v*f
        G.append(p)
    return tuple(c*prod(factorial(b-a) for a,b in zip(s,s[1:])) for c in G[-1])
@cache
def parts(n,k=1):
    if n==0:return ((),)
    return tuple((j,)+p for j in range(k,n+1) for p in parts(n-j,j))
def vectors(n,r):
    # For even rank start with a rank-two restriction of a simple matroid,
    # for odd rank start with one point, then group all remaining steps in pairs.
    cuts=[]
    def visit(s,k):
        if len(s)-1==r:
            if s[-1]==n:cuts.append((s,flag(s)))
            return
        for t in range(s[-1]+1,n-r+len(s)+1):
            if not (len(s)==1 and t!=1):visit(s+(t,),k+1)
    visit((0,),0)
    D=dict(cuts)
    for j in range(r-1,0,-2):
        N={}
        for s in D:
            if s[j]!=s[j-1]+1:continue
            u,v=s[j-1],s[j+1]
            for p in ([(1,)*(v-u)] if j==1 else parts(v-u)):
                if len(p)<2:continue
                V=[D[s[:j]+(u+i,)+s[j+1:]] for i in p]
                N[s[:j]+(p,)+s[j+1:]]=tuple(map(sum,zip(*V)))
        D=N
    return D.values()
from fractions import Fraction
from math import floor
ts=time.monotonic()
for n in [15,16,17,18,19]:
    for r in range(5,n+1):
        P=list(vectors(n,r))
        roots=np.array([sorted(-np.roots(p[::-1])) for p in P])
        if np.iscomplexobj(roots):print(n,r,'bad summand');continue
        L=np.min(roots,axis=0);U=np.max(roots,axis=0)
        if any(L[1:]<=U[:-1]):print(n,r,'no common separators',flush=True);continue
        V=[]
        for a,b in zip(U,L[1:]):
            for d in range(1,10000):
                k=floor(a*d)+1
                if k<b*d:break
            V.append(Fraction(k,d))
        assert all(p[0]>0 and p[-1]>0 and all((-1)**i*sum(c*(-x.numerator)**j*x.denominator**(len(p)-1-j) for j,c in enumerate(p))>0 for i,x in enumerate(V,1)) for p in P)
        print(n,r,len(P),','.join(map(str,V)),flush=True)
        if time.monotonic()-ts>170:break
    if time.monotonic()-ts>170:break
```
