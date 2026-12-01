```python
# Independent recomputation from Mobius numbers, not the flag-h/gamma evaluator.
import sympy as sp
from math import comb
from functools import lru_cache

x, t = sp.symbols("x t")
q, n, N, B = 17, 8, 17**4, 17**16

@lru_cache(None)
def gaussian(d, k):
    if not 0 <= k <= d:
        return 0
    num = den = 1
    for i in range(k):
        num *= q**(d-i)-1
        den *= q**(k-i)-1
    assert num % den == 0
    return num // den

def mobius_abs_projective(d):
    return q**comb(d, 2)

def lower_mobius_sum(d, b, k):
    return sum(gaussian(d, a)*comb(b, k-a)*mobius_abs_projective(a)
               for a in range(max(0,k-b), min(d,k)+1))

def upper_top_abs(a, b, ambient_n=n, ambient_N=N):
    j = a+b
    signed_sum = sum((-1)**k*lower_mobius_sum(ambient_n-a, ambient_N-b, k)
                     for k in range(5-j))
    return (-1)**(5-j)*(-signed_sum)

def local_rank3_weight(a, b):
    # Sum_{rank-one P < F} |mu(P,F)| for a rank-three F of type (a,b).
    assert a+b == 3
    geometric = gaussian(a,1)*mobius_abs_projective(a-1) if a else 0
    return geometric + b*mobius_abs_projective(a)

def aggregate(j, weight):
    baseline = sum(gaussian(n,a)*comb(N,j-a)*weight(a,j-a)*upper_top_abs(a,j-a)
                   for a in range(j+1))
    correction_per_block = sum(
        gaussian(4,a)*comb(1,j-a)*weight(a,j-a)*mobius_abs_projective(4-a)
        for a in range(max(0,j-1),j+1))
    return baseline - B*correction_per_block

mu_top_abs = upper_top_abs(0,0) - B*mobius_abs_projective(4)
T1, T2, T3 = [aggregate(j,lambda a,b: mobius_abs_projective(a)) for j in (1,2,3)]
T13 = aggregate(3,local_rank3_weight)

# Theorem 4.1: subsequent rank gaps must all be at least two.
a = mu_top_abs
b = a+T1+T2+T3
c = a+T1+2*T2+T3+T13
P = sp.Poly(a*x**4+b*x**3+c*x**2+b*x+a,x)

expected = [
    1367432169863264385040621589,
    6146759852613225191558773399,
    9644479362663705620726871319,
    6146759852613225191558773399,
    1367432169863264385040621589,
]
assert list(map(int,P.all_coeffs())) == expected
assert a % 289 == b % 289 == c % 289 == 0
A, C1, C2 = a//289, b//289, c//289
D = C1*C1-4*A*(C2-2*A)
assert D == -132454942366762146525671429888069991235514116595
primitive = P.as_expr()/289
assert sp.expand(4*A*primitive -
                 ((2*A*(x*x+1)+C1*x)**2-D*x*x)) == 0

# Exact field definition for the graph-code coloring.
f = sp.Poly(t**4-3,t,modulus=17)
r = sp.rem(sp.Poly(t**289-t,t,modulus=17),f)
assert r == sp.Poly(-2*t,t,modulus=17)
assert sp.gcd(f,r).degree() == 0
assert f.is_irreducible

# Baseline control: Boolean rank five gives the Eulerian polynomial A_5.
N0 = 5
m0 = upper_top_abs(0,0,ambient_n=0,ambient_N=N0)
T = [comb(N0,j)*upper_top_abs(0,j,ambient_n=0,ambient_N=N0)
     for j in (1,2,3)]
u13 = comb(N0,3)*3*upper_top_abs(0,3,ambient_n=0,ambient_N=N0)
assert [m0,m0+sum(T),m0+T[0]+2*T[1]+T[2]+u13] == [1,26,66]

print("Independent Mobius-chain recomputation agrees exactly.")
print("K = F_17[t]/(t^4-3); irreducibility checked exactly.")
print("|E| =", (17**8-1)//16+17**4)
print("Number of coalesced blocks =",B)
print("T1,T2,T3,T13 =",T1,T2,T3,T13)
print("Dual Chow polynomial =",P.as_expr())
print("Primitive reciprocal-quadratic discriminant =",D)
print("Exact sum-of-squares identity verified.")
```
