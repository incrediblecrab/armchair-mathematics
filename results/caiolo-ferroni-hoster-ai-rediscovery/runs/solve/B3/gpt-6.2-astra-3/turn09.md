```python
from math import comb
from fractions import Fraction
from functools import cache
import numpy as np
@cache
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@cache
def W(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
def top(B,aug=0):
    r=len(B)
    if r==0:return (1,)
    p=[0]*((r-1+aug)//2+1)
    for i,a in enumerate(B):
        d=r-1-i
        for j,c in enumerate(a):
            for k,b in enumerate(W(d+aug)):
                p[j+k]+=(-1)**d*c*b
    return tuple(p)
@cache
def boolean(r):
    return top([tuple(comb(r,i)*x for x in boolean(i)) for i in range(r)],1)
# Original PG size and full-span subsets of cardinality i
def N(j,q):return (q**j-1)//(q-1)
@cache
def full(j,i,q):
    if i<j:return 0
    return comb(N(j,q),i)-sum(ga(j,s,q)*full(s,i,q) for s in range(j))
@cache
def C(d,q,l,r):
    B=[[0]*(i//2+1) for i in range(r)]
    for i in range(r):
        c=sum(ga(d,s,q)*full(s,i,q) for s in range(max(0,i-l+1),min(d,i)+1))
        for j,a in enumerate(boolean(i)):B[i][j]+=c*a
    for s in range(d):
        i=s+l
        if i>=r or N(s,q)<i:continue
        for j,a in enumerate(C(s,q,l,i)[1]):B[i][j]+=ga(d,s,q)*a
    return top(B),top(B,1)
def check(p):
    d=len(p)-1
    u=Fraction(p[0],p[1])
    v=[float(x*u**j/p[0]) for j,x in enumerate(p)]
    roots=np.sort(np.roots(v[::-1]))
    if max(abs(roots.imag))>1.e-7:return False
    # Certify d distinct negative roots by alternating signs at d-1 separators
    for i in range(1,d):
        f=Fraction(float((roots[i]+roots[i-1])/2))*u
        a,b=f.as_integer_ratio()
        if sum(x*a**j*b**(d-j) for j,x in enumerate(p))*(-1)**(d-i)<=0:return False
    return all(x>0 for x in p)
for r in (5,6,7,8,10,12,16,20):
    n=0
    for q in (2,4,17,257,65536):
        for d in range(2,r+2):
            for l in range(max(0,r-d),r-1):
                if N(d,q)<r:continue
                p=C(d,q,l,r)[0]
                if not check(p):
                    import sympy as sp
                    x=sp.symbols('x')
                    z=sp.Poly.from_list(p[::-1],x).sqf_part()
                    if z.count_roots(-sp.oo,0)<z.degree():
                        print('FAIL',d,q,l,r,p,flush=True);quit()
                n+=1
    print(r,n,flush=True)
```
