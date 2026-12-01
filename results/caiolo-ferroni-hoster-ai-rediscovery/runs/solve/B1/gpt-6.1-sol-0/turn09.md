```python
from math import gcd
from functools import reduce, lru_cache
import sympy as sp

x, u = sp.symbols("x u")
a = 1367432169863264385040621589
b = 6146759852613225191558773399
c = 9644479362663705620726871319
H = a*x**4 + b*x**3 + c*x**2 + b*x + a
Delta = 4*a*(c-2*a) - b*b
assert Delta == 11062769241414341239970603495681493737981374532130995
assert sp.expand(4*a*H - (2*a*x*x + b*x + 2*a)**2 - Delta*x*x) == 0
assert Delta > 0
print("Exact certificate: 4*a*H(x) = (2*a*x^2 + b*x + 2*a)^2 + Delta*x^2")
print("Delta =", Delta)
print("Coefficient gcd =", reduce(gcd, (a,b,c)))

f = sp.Poly(u**4+u+4, u, modulus=17)
R = sp.Poly(u,u,modulus=17)
for j in range(1,5):
    R = sp.rem(R**17, f)
    if j == 2:
        R2 = R
assert R == sp.Poly(u,u,modulus=17)
assert sp.gcd(f,R2-sp.Poly(u,u,modulus=17)).degree()==0
print("Field irreducibility certificate:")
print("u^(17^2) mod f =", R2.as_expr())
print("gcd(f, u^(17^2)-u) =", sp.gcd(f,R2-sp.Poly(u,u,modulus=17)).as_expr())
print("u^(17^4) mod f =", R.as_expr())

from math import comb
q, N = 17, 17**4

@lru_cache(None)
def gaussian(d,k):
    if k<0 or k>d: return 0
    A=B=1
    for j in range(k):
        A*=q**(d-j)-1
        B*=q**(k-j)-1
    return A//B

@lru_cache(None)
def flag(d,n,S):
    if not S: return 1
    k=S.bit_length()
    return sum(gaussian(d,i)*comb(n,k-i)*flag(i,k-i,S^(1<<(k-1)))
               for i in range(max(0,k-n),min(d,k)+1))

F = [flag(8,N,S) +
     (q**16*(flag(4,1,S^8)-flag(4,1,S)) if S&8 else 0)
     for S in range(16)]
B = F[:]
for i in range(4):
    for S in range(16):
        if S & (1<<i): B[S]-=B[S^(1<<i)]
g0,g1,g2 = B[15],B[14]+B[13]+B[11],B[10]
assert sp.expand(g0*(1+x)**4+g1*x*(1+x)**2+g2*x*x-H)==0
print("Exact flag recurrence reproduces the certified polynomial.")
for S in (15,14,13,11,10):
    print("beta",tuple(i+1 for i in range(4) if S&(1<<i)), "=", B[S])
```
