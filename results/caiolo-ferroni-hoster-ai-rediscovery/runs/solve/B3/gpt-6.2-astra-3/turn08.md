```python
from math import comb
from functools import cache
import sympy as sp
from itertools import accumulate
@cache
def w(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
@cache
def stir(n,k):
    if n==0:return int(not k)
    return (stir(n-1,k-1) if k else 0)+k*stir(n-1,k)
@cache
def row(n,m):
    return [sum(comb(n,j)*m**(j-i)*stir(j,i) for j in range(i,n+1)) for i in range(n+1)]
# n original rank, truncate by h. Corank i>0 comes from original corank i+h.
@cache
def H(n,m,h):
    r=n-h
    p=[(-1)**(r-1)*v for v in w(r-1)]
    for i in range(1,r):
        b=(-1)**(r-1-i)*row(n,m)[i+h]
        for j,c in enumerate(H(i+h,m,h)):
            for k,v in enumerate(w(r-i)):p[j+k]+=b*c*v
    return tuple(p)
# Certify distinct negative zeros via signs at rational test points.
import mpmath as mp
mp.mp.dps=90
def rr(p):
    # inductively interlace with derivative, bisection; numerical screen
    if len(p)<3:return True
    p=[mp.mpf(v)/p[0] for v in p]
    dp=p
    deriv=[dp]
    while len(dp)>2:
        dp=[i*dp[i] for i in range(1,len(dp))]
        deriv.append(dp)
    roots=[-dp[0]/dp[1]]
    for d in reversed(deriv[:-1]):
        bounds=[-max(1+abs(a/d[-1]) for a in d[:-1])]+roots+[mp.mpf(0)]
        vals=[mp.polyval(d[::-1],x) for x in bounds]
        if any(a*b>=0 for a,b in zip(vals,vals[1:])):return False
        roots=[]
        for a,b,fa in zip(bounds,bounds[1:],vals):
            for _ in range(85):
                c=(a+b)/2
                if mp.polyval(d[::-1],c)*fa>0:a=c
                else:b=c
            roots.append((a+b)/2)
    return True
# Exact root check via coefficient signs under rational interval subdivisions (Descartes).
def certify(p):
    d=len(p)-1
    # Substitute x=-z/(1-z); transform power basis into Bernstein coordinates scaled by binom(d,j).
    from fractions import Fraction
    drow=[sum(Fraction((-1)**i*p[i]*comb(j,i),comb(d,i)) for i in range(j+1)) for j in range(d+1)]
    Q=[([int(x*sp.factorial(d)) for x in drow],0)]
    roots=0
    while Q:
        b,dep=Q.pop()
        s=[v>0 for v in b if v]
        changes=sum(u!=v for u,v in zip(s,s[1:]))
        if changes<=1:
            roots+=changes;continue
        if dep>=110:return False
        l=[];r=[]
        for k in range(d+1):
            l.append(b[0]<<(d-k));r.append(b[-1]<<(d-k))
            b=[a+c for a,c in zip(b,b[1:])]
        if l[-1]==0:roots+=1
        Q.extend(((l,dep+1),(r[::-1],dep+1)))
    return roots==d
for r in (5,6,9,16,25,40,64):
    ok=0
    for m in (1,2,7,128,99991):
        for h in (0,1,3,7):
            p=H(r+h,m,h)
            if not certify(p):
                print("investigate",r,m,h,p,flush=True);quit()
            ok+=1
    print(r,ok,flush=True)
```
