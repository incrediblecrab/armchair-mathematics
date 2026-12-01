```python
from math import comb
from functools import cache
import sympy as S
@cache
def U(r,n,e):
    if not r:return (1,)
    p=[0]*((r-e)//2+1)
    for j in range(r):
        for i in range((r-j-e)//2+1):
            c=(-1)**(r-j-1+i)*comb(r-j-e-i,i)*comb(n,j)
            for k,v in enumerate(U(j,j,0)):p[i+k]+=c*v
    return tuple(p)
N,H,A,D,T=S.symbols("n h A D t")
def binom(x,j):
    return S.prod(x-i for i in range(j))/S.factorial(j)
def up(r,n,e,t):
    return sum((-1)**(r-j-1+i)*comb(r-j-e-i,i)*binom(n,j)*t**i*
               sum(t**k*v for k,v in enumerate(U(j,j,0))) for j in range(r) for i in range((r-j-e)//2+1))
def pure(r,t):
    b=binom(H,r-1)
    return S.Poly(b*up(r,N,1,t)+binom(N,r-1)*(up(r-1,H,0,t)-b*up(r-1,r-1,0,t)),H,N).as_expr()
for r in (5,6):
    for t in [-1,S.Rational(-1,2),S.Rational(-1,3),S.Rational(-1,4)]:
        # n>=h+1>=r. Test sign after affine shifts or binomial basis.
        f=pure(r,t)
        poly=S.Poly(f.subs({N:A+D+r,H:A+r-1}),A,D)
        sig=set(S.sign(c) for c in poly.coeffs())
        print(r,t,"coef signs",sig)
        if sig=={-1} and r==5:
            print("factor",S.factor(f))
            break
```
