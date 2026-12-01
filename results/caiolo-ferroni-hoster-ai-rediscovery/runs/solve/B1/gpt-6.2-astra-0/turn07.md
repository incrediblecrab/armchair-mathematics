```python
from math import comb
from functools import lru_cache as memo
from fractions import Fraction
import numpy as np
@memo(None)
def Q(d,k,q):
    if k==0 or k==d:return 1
    if not 0<=k<=d:return 0
    return Q(d-1,k-1,q)+q**k*Q(d-1,k,q)

# Orbit types of proper flats: (a,i,j), where a is rational dimension,
# i intersection with supporting s-space, j selected generic points (-1 = all, saturated).
def calculate(d,s,n,q,r):
    L=[(a,i,j) for a in range(min(d,r-1)+1) for i in range(max(0,a+s-d),min(a,s)+1)
       for j in ([-1] if i==s else range(min(n,s-i-1,r-1-a)+1))]
    rd=[a+max(j,0) for a,i,j in L]+[r]
    L.append((d,s,-1))
    # C[h][l] = lower flats of type l in one upper of type h
    K=len(L)
    L1=sorted(zip(rd,L))
    rd,L=map(list,zip(*L1))
    C=[[0]*K for _ in L]
    for h,(b,k,u) in enumerate(L):
        for l,(a,i,j) in enumerate(L[:h+1]):
            if i>k or a-i>b-k or (j==-1 and u!=-1) or (u!=-1 and j>u):continue
            cnt=Q(k,i,q)*Q(b-k,a-i,q)*q**((a-i)*(k-i))
            if j!=-1:cnt*=comb(n if u==-1 else u,j)
            C[h][l]=cnt
    # aggregate incidence inverse gives lower counts times interval mu, by quotient of invariant matrices
    I=[[0]*K for _ in L]
    H=[]
    for h in range(K):
        I[h][h]=1
        for l in range(h):
            I[h][l]=-sum(C[h][k]*I[k][l] for k in range(l,h))
        p=[abs(I[h][0])]+[0]*max(0,rd[h]-1)
        for l in range(h):
            c=abs(I[h][l])
            if not c:continue
            for b in range(1,rd[h]-rd[l]):
                for k,v in enumerate(H[l]):p[k+b]+=c*v
        H.append(p)
    h=H[-1]
    assert h==h[::-1]
    g=[]
    for i in range((r-1)//2+1):g.append(h[i]-sum(x*comb(r-1-2*j,i-j) for j,x in enumerate(g)))
    return h,g
def test(g):
    if len(g)==3:return g[1]**2<4*g[0]*g[2]
    if len(g)==4:
        a,b,c,d=g
        return b*b*c*c-4*a*c**3-4*b**3*d+18*a*b*c*d-27*a*a*d*d<0
    roots=np.roots([float(Fraction(v*g[0]**(i-1),g[1]**i)) if i else 1 for i,v in enumerate(g)][::-1])
    return max(abs(x.imag/x.real) for x in roots)>1.e-6
def run():
    for r in range(5,14):
        for d in (r,r+2):
            for s in range(2,min(r+1,d+1)):
                for q in (2,7,101):
                    for n in (1,3,q,q*q,q**(d-1),q**(2*d)):
                        h,g=calculate(d,s,n,q,r)
                        if test(g):print("FOUND",r,d,s,n,q,h,g);return
        print("done",r,flush=True)
run()
```
