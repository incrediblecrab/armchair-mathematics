```python
# Independent count by the actual hyperplane types after coalescence.
from functools import lru_cache
from itertools import combinations
from math import comb
import sympy as sp

q = 17
N = q**4
B = q**16

@lru_cache(None)
def gaussian(n, k):
    if not 0 <= k <= n:
        return 0
    num = den = 1
    for i in range(k):
        num *= q**(n-i)-1
        den *= q**(k-i)-1
    assert num % den == 0
    return num//den

@lru_cache(None)
def flag(a, b, S):
    if not S:
        return 1
    k = S[-1]
    return sum(gaussian(a,j)*comb(b,k-j)*flag(j,k-j,S[:-1])
               for j in range(max(0,k-b), min(a,k)+1))

def subsets(U):
    U = tuple(U)
    for k in range(len(U)+1):
        yield from combinations(U,k)

# (Number of hyperplanes, geometric dimension, coloop count).
# New hyperplanes have the lower ranks of PG(3,q) plus one coloop.
types = [
    (gaussian(8,4)-B, 4, 0),
    (N*gaussian(8,3)-B*gaussian(4,3), 3, 1),
    (B, 4, 1),
] + [(gaussian(8,a)*comb(N,4-a), a, 4-a) for a in range(3)]
assert all(count >= 0 for count,a,b in types)

alpha = {}
for S in subsets(range(1,5)):
    if 4 not in S:
        alpha[S] = flag(8,N,S)
    else:
        alpha[S] = sum(count*flag(a,b,S[:-1]) for count,a,b in types)

def beta(S):
    return sum((-1)**(len(S)-len(T))*alpha[T] for T in subsets(S))

selected = {S: beta(S) for S in [(1,2,3,4),(2,3,4),(1,3,4),(1,2,4),(2,4)]}
g0 = selected[(1,2,3,4)]
g1 = selected[(2,3,4)] + selected[(1,3,4)] + selected[(1,2,4)]
g2 = selected[(2,4)]
x = sp.Symbol("x")
P = sp.Poly(g0*(1+x)**4+g1*x*(1+x)**2+g2*x**2,x)
a = 4731599203679115519171701
b = 21269065233955796510583991
c = 33371900908870953704937271
assert P.as_expr() == 289*(a*x**4+b*x**3+c*x**2+b*x+a)
D = b*b-4*a*(c-2*a)
assert D == -132454942366762146525671429888069991235514116595
assert sp.expand(4*a*P.as_expr()/289 -
                 ((2*a*(x*x+1)+b*x)**2-D*x*x)) == 0

print("Post-coalescence hyperplane types (count,a,b):")
for row in types:
    print(row)
print("Selected flag h-numbers:", selected)
print("Gamma coefficients:",g0,g1,g2)
print("Independent hyperplane-type count agrees with both earlier computations.")
print("Exact certificate D =",D)
print("Exact sum-of-squares certificate checked.")
```
