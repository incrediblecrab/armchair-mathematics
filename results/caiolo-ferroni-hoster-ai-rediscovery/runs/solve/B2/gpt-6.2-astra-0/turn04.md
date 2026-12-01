```python
from math import comb
from functools import cache
from itertools import product
import sympy as s

q=31
m=q**4
@cache
def G(n,k):
    if not 0<=k<=n: return 0
    z=1
    for i in range(k):
        z=z*(q**(n-i)-1)//(q**(i+1)-1) if i==0 else z   # use product ratio below
    from math import prod
    return prod(q**(n-i)-1 for i in range(k))//prod(q**(i+1)-1 for i in range(k))
def count(d,n,a,b):
    return G(d,a)*comb(n,b) if b<=n else 0
# Key (rank,geometric dimension,number of auxiliary points).
sizes={(r,a,r-a):count(8,m,a,r-a) for r in range(5) for a in range(r+1)}
sizes[4,4,0]-=q**16
sizes[4,3,1]-=G(4,3)*q**16
sizes[4,4,1]=q**16
upper={}
for (r,a,b),N in sorted(sizes.items(),reverse=True):
    upper[r,a,b]=-N-sum(v*count(d,n,a,b) for (h,d,n),v in upper.items() if h>r)
# upper[t] is the sum of mu(F,top) over flats of type t, not an average.
for r in range(4):
    print("upper sums in geometric-dimension order",r,[upper[r,a,r-a] for a in range(r+1)])

@cache
def small(a,b):
    r=a+b
    H=[q**comb(a,2)]+[0]*max(r-1,0)
    for d,n in product(range(a+1),range(b+1)):
        k=d+n
        if k+2>r: continue
        factor=count(a,b,d,n)*q**comb(a-d,2)
        for i,v in enumerate(small(d,n)):
            for j in range(1,r-k): H[i+j]+=factor*v
    return H
H=[abs(upper[0,0,0]),0,0,0,0]
for (r,a,b),v in upper.items():
    if r>3: continue
    for i,w in enumerate(small(a,b)):
        for j in range(1,5-r): H[i+j]+=abs(v)*w
print("H",H)
u=H[0]; v=H[1]-4*u; w=H[2]-6*u-2*v
print("gamma",u,v,w,"D",v*v-4*u*w)
t=s.symbols('t')
for c in range(1,31):
    f=s.Poly(t**4+t+c,t,modulus=31)
    if f.is_irreducible:
        print("irreducible",f.as_expr())
        break
```
