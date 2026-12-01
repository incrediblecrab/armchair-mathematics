```python
from math import comb
from functools import cache
import sympy as S
@cache
def B(n,k,q):
    if not k:return 1
    return B(n,k-1,q)*(q**(n-k+1)-1)//(q**k-1)
@cache
def Z(d):return tuple((-1)**i*comb(d-i,i) for i in range(1+d//2))
@cache
def PG(n,r,q,h):
    if not r:return (1,)
    p=[0]*(1+(r-h)//2)
    for i in range(r):
        for j,z in enumerate(Z(r-i-h)):
            m=(-1)**(r-i+1)*B(n,i,q)*z
            for k,f in enumerate(PG(i,i,q,0)):p[k+j]+=m*f
    return tuple(p)
def calc(n,r,m,q,count):
    return [x+count*(a-B(m,r-1,q)*b) for x,a,b in zip(PG(n,r,q,1),PG(m,r-1,q,0),PG(r-1,r-1,q,0))]
x=S.symbols('x')
def cert(g):
    from functools import reduce
    from math import gcd
    R=reduce(gcd,g)
    p=S.Poly.from_list([a//R for a in g[::-1]],x)
    return p.count_roots(-S.oo,0)
for n,r,m,q in [(22,13,21,65536),(57,13,23,65536),(13,7,7,2),(14,7,7,16),(14,7,7,65536),(32,16,16,256)]:
    C=B(n,r-1,q)//B(m,r-1,q)
    g=calc(n,r,m,q,C)
    print("ideal packing",n,r,m,q,cert(g),"/",len(g)-1,"negative gamma roots",flush=True)
```

