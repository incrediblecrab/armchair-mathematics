```python
from math import comb
from functools import cache
from itertools import combinations
import sympy as sp
z=sp.Symbol("z")
q=19
for c in range(1,19):
    if sp.Poly(z**4+z+c,z,modulus=q).is_irreducible:
        print("field polynomial",z**4+z+c)
        break

@cache
def gaussian(n,k):
    if not 0 <= k <= n:return 0
    if k==0 or k==n:return 1
    return gaussian(n-1,k)+q**(n-k)*gaussian(n-1,k-1)

m=q**4
blocks=q**16
@cache
def flags(a,b,S):
    if not S:return 1
    k=S[-1]
    return sum(gaussian(a,i)*comb(b,k-i)*flags(i,k-i,S[:-1]) for i in range(max(0,k-b),min(k,a)+1))

def alpha(S):
    if 4 not in S:return flags(8,m,S)
    T=S[:-1]
    result=blocks*flags(4,1,T)
    for i in range(5):
        h=gaussian(8,i)*comb(m,4-i)
        if i==4:h-=blocks
        if i==3:h-=blocks*gaussian(4,3)
        assert h>=0
        result+=h*flags(i,4-i,T)
    return result
def beta(S):
    return sum((-1)**(len(S)-k)*sum(alpha(T) for T in combinations(S,k)) for k in range(len(S)+1))
terms=[beta(s) for s in [(1,2,3,4),(2,3,4),(1,3,4),(1,2,4),(2,4)]]
print("h",terms)
A,B,D=terms[0],sum(terms[1:4]),terms[4]
p=sp.Poly(A*(1+z)**4+B*z*(1+z)**2+D*z*z,z)
print(p.all_coeffs(),B*B-4*A*D,p.count_roots(-sp.oo,sp.oo))
print("geometric points",(q**8-1)//(q-1),"aux",m)
```
