```python
from math import comb
from fractions import Fraction
from functools import cache
import random, numpy as np
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    if q==1:return comb(n,k)
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
def N(n,q):return n if q==1 else (q**n-1)//(q-1)
@cache
def full(s,j,q):
    if j<s:return 0
    return comb(N(s,q),j)-sum(G(s,k,q)*full(k,j,q) for k in range(s))
@cache
def distr(P,j):
    n,q,k=P
    v=[G(n,s,q)*full(s,j,q) for s in range(min(k,j+1))]
    if j>=k:v.append(comb(N(n,q),j)-sum(v))
    return [(j-s,u) for s,u in enumerate(v) if u]
@cache
def flats(P,r):
    n,q,k=P
    return [(j,(j,q,j),G(n,j,q)) for j in range(min(r,k))]+([(k,P,1)] if k<r else [])
@cache
def W(d):return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
def top(B,a):
    r=len(B)
    if not r:return (1,)
    p=[0]*((r-1+a)//2+1)
    for i,b in enumerate(B):
        for j,c in enumerate(b):
            for k,v in enumerate(W(r-1-i+a)):p[j+k]+=(-1)**(r-1-i)*c*v
    return tuple(p)
@cache
def boolean(j):
    return top([tuple(comb(j,i)*x for x in boolean(i)) for i in range(j)],1)
@cache
def C(P,Q,l,r):
    B=[[0]*(i//2+1) for i in range(r)]
    if l:
        for i in range(r):
            c=sum(u*v for j in range(i+1) for a,u in distr(P,j) for b,v in distr(Q,i-j) if a+b<l)
            for k,x in enumerate(boolean(i)): B[i][k]=c*x
    for i,A,u in flats(P,r-l):
        for j,D,v in flats(Q,r-l-i):
            z=i+j+l
            if N(A[0],A[1])+N(D[0],D[1])<z:continue
            for k,x in enumerate(C(A,D,l,z)[1]):B[z][k]+=u*v*x
    return top(B,0),top(B,1)
def check(p):
    u=Fraction(p[0],p[1])
    roots=np.sort(np.roots([float(v*u**i/p[0]) for i,v in reversed(list(enumerate(p)))]))
    if max(abs(roots.imag))>1.e-8:return False
    d=len(p)-1
    for i in range(1,d):
        a,b=(Fraction(float((roots[i]+roots[i-1])/2))*u).as_integer_ratio()
        if a>=0 or sum(x*a**j*b**(d-j) for j,x in enumerate(p))*(-1)**(d-i)<=0:return False
    return p[0]>0 and p[-1]>0
random.seed(12315)
for r in (5,6,7,8,9,10,12,16):
    seen=set()
    for trial in range(700):
        l=random.randrange(1,r-2)
        def component():
            q=random.choice([1,1,1,2,7,128])
            k=random.randrange(1,r-l+1)
            n=k+random.choice([0,2,5,50,10000] if q==1 else [0,0,1,3])
            return n,q,k
        P,Q=sorted([component(),component()])
        if P[2]+Q[2]+l<r or N(*P[:2])+N(*Q[:2])<r or (P,Q,l) in seen:continue
        seen.add((P,Q,l))
        p=C(P,Q,l,r)[0]
        if not check(p):
            import sympy as sp
            x=sp.symbols('x')
            f=sp.Poly.from_list(p[::-1],x).sqf_part()
            if f.count_roots(-sp.oo,0)!=f.degree():
                print('FAIL',P,Q,l,r,p,flush=True);quit()
    print(r,len(seen),flush=True)
```

