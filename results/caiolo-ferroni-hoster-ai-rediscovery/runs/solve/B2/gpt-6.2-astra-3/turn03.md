```python
from math import comb
from functools import lru_cache as memo
from itertools import combinations as C, combinations_with_replacement as CW
import sympy as sp
x=sp.Symbol('x')
def subs(S):
    for k in range(len(S)+1):yield from C(S,k)
def gam(r,f):
    A=tuple(range(1,r))
    return [sum(sum((-1)**(len(A)-k-len(T))*f(T) for T in subs(tuple(i for i in A if i not in S))) for S in C(A[:-1],k) if all(b>a+1 for a,b in zip(S,S[1:]))) for k in range((r-1)//2+1)]
def test(name,g):
    p=sp.Poly.from_list(g[::-1],x)
    ok=sum(t.count_roots(-sp.oo,0)*e for t,e in p.sqf_list()[1])==p.degree()
    print(name,ok,[round(i/g[0],8) for i in g],flush=True)
    if not ok: print("WITNESS",g,flush=True)
@memo(None)
def ga(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@memo(None)
def pf(q,d,n,S):
    if not S:return 1
    s=S[-1]
    return sum(ga(d,a,q)*comb(n,s-a)*pf(q,a,s-a,S[:-1]) for a in range(max(0,s-n),min(d,s)+1))
def cf(q,n):
    def f(S):
        z=pf(q,6,n,S)
        if S and S[-1]==6:z+=q**6*comb(n,4)*(pf(q,3,4,S[:-1])-pf(q,3,4,S))
        return z
    return f
def af(q,m):
    a=q**4;b=q**3*(q**3+q*q+q+1);c=q*q*(q*q+1)*(q*q+q+1)
    d=a*comb(m,2)+comb(m,3);u=m*q*q*(q*q+1)
    return {():1,(1,):a+m,(2,):b+a*m+comb(m,2),(3,):c+d,
    (1,2):q*b+2*(a*m+comb(m,2)),(1,3):q*q*c+u+3*d,
    (2,3):(q*q+q)*c+q*q*u+3*d,(1,2,3):q*(q*q+q)*c+2*q*q*u+6*d}.__getitem__
def square(f,S):
    val=0
    for A in CW(range(5),len(S)):
        B=tuple(s-a for s,a in zip(S,A))
        if B and (B[0]<0 or B[-1]>4 or any(b<a for a,b in zip(B,B[1:]))):continue
        val+=f(tuple(sorted(set(A)-{0,4})))*f(tuple(sorted(set(B)-{0,4})))
    return val
for q in (2,5,97,512,10009):
    test(('projective',q),gam(7,cf(q,q**3)))
for q in (3,17,97,1009):
    f=af(q,(q*q+1)//2)
    h=memo(None)(lambda S:square(f,S))
    for r in (6,7,8):test(('affine-square',q,r),gam(r,h))
for d in (3,4,5,6,7,8):
    for r in (5,7,9):
        q=1009
        for n in (r,q,q*q,q**3):
            if d+n>=r:test(('truncPG+free',d,n,r),gam(r,lambda S:pf(q,d,n,S)))
```

