```python
from math import comb, gcd
from functools import cache, reduce
import sympy as S
@cache
def B(n,k,q):
    if not k:return 1
    return B(n,k-1,q)*(q**(n-k+1)-1)//(q**k-1)
@cache
def Z(d):return tuple((-1)**i*comb(d-i,i) for i in range(1+d//2))
@cache
def G(a,b,r,h,q,Q):
    if not r:return (1,)
    p=[0]*(1+(r-h)//2)
    for i in range(min(r,a+1)):
        for j in range(min(r-i,b+1)):
            d=r-i-j
            A=G(i,j,i+j,0,q,Q)
            for k,c in enumerate(Z(d-h)):
                m=B(a,i,q)*B(b,j,Q)*(-1)**(d+1)*c
                for l,f in enumerate(A):p[k+l]+=m*f
    return tuple(p)
g=G(7,8,12,1,256,2**128)
x=S.symbols('x')
p=S.Poly.from_list([a//reduce(gcd,g) for a in reversed(g)],x)
print('Turn 17 candidate: degree',p.degree(),'exact distinct negative roots',p.count_roots(-S.oo,0))
```
