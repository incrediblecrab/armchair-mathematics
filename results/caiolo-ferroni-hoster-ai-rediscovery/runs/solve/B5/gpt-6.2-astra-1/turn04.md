```python
# Use only flat counts and contractions. By Propositions 4.6-4.7,
# (F*)^{-1} H* = (zeta^rev)^sgn. On a positive-rank interval this gives
# H*(M)=(-x)^r - sum_{F>bottom} (-1)^rk(F) [rk(F)+1]_x H*(M/F).
# Test Dowling geometries (including partition lattices) and truncations.
# Their interval above a flat with k nonzero blocks is another Q_k(q).
from math import comb,gcd
from functools import cache
from time import monotonic
from sympy import Poly, symbols
x=symbols('x')
@cache
def S(n,k):
    if n==0 or k==0 or k>n:return int(n==k)
    return k*S(n-1,k)+S(n-1,k-1)
@cache
def W(n,k,q):
    return sum(comb(n,j)*S(j,k)*q**(j-k) for j in range(k,n+1))
def Hrec(r,terms):
    if not r:return (1,)
    p=[0]*r+[(-1)**r]
    for d,count,h in terms:
        a=count*(-1)**(d+1)
        for j,c in enumerate(h):
            for i in range(d+1):p[i+j]+=a*c
    assert p[-1]==0 and p[:-1]==p[-2::-1]
    return tuple(p[:-1])
@cache
def H(n,r,q):
    if not r:return (1,)
    return Hrec(r,[(r,1,(1,))]+[(d,W(n,n-d,q),H(n-d,r-d,q)) for d in range(1,r)])
def gamma(h):
    d=len(h)-1; a=list(h[:d//2+1])
    for i in range(len(a)):
        for j in range(i+1,len(a)):a[j]-=a[i]*comb(d-2*i,j-i)
    return a
def real(g):
    if len(g)<3:return True
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    p=Poly.from_list(g[::-1],x)
    return p.count_roots(-float('inf'),0)==p.degree() or all(t.count_roots(-float('inf'),0)==t.degree() for t,e in p.sqf_list()[1])
print('partition-check',H(6,6,1),flush=True)
start=monotonic();tests=0;bad=None
for n in range(5,24):
 for q in [1,2,3,7,17,101,1009,10**6]:
    for r in sorted(set([5,6,n,n-1,n-2,(n+1)//2])):
        if r<5:continue
        h=H(n,r,q);g=gamma(h);tests+=1
        if not real(g):bad=(n,q,r,h,g);break
    if bad or monotonic()-start>200:break
 if bad or monotonic()-start>200:break
print('Dowling/truncated Dowling cases',tests,'failure',bad)
```
