```python
import sympy as S
from collections import Counter
from functools import cache
from itertools import permutations
from math import factorial, prod

q, z = S.symbols("q z")  # z represents q^r, with r=m-1
def b(a, c=0):
    return (1-z**a*q**c)/(1-q)  # [ar+c]
def h(c):
    return b(0, c)

# After clearing L, the two signed pairs have common factors
# q^r[r+1][B+7] and q^(r-1)[4][r], respectively.
X = h(3)*h(2)*b(1,1)*b(2,2)*b(3) - h(4)*b(1)*b(2,1)*b(3,2)
Y = h(3)*b(3,4)**2*b(1,1)*b(2,1) - b(1,2)*b(2,2)*b(3,2)*b(3,6)
Xpos = (q*h(2)*b(1,1)*b(2,2)*b(3)
        + h(4)*(z*b(2)*b(2,2) + z**2*q*b(1)**2))
Ypos = (z**3*q**2*h(2)**2*h(3)*b(1,1)*b(2,1)
        + b(3,2)*b(3,6)*(q*h(2)*b(1)*b(2,1) + z*q**2*b(1,-1)))
for name, difference in (("X-Xpos", X-Xpos), ("Y-Ypos", Y-Ypos)):
    residual = S.cancel(difference)
    print(name, "in Q(q,z):", residual)
    assert residual == 0

# For r>=2 every factor of L occurs in the cell product. For r=1
# the cell product divided by L is [3][8]/[5].
raw1 = (z*b(1,1)*b(3,6)*X + z/q*h(4)*b(1)*Y).subs(z, q)
N = S.Poly(S.cancel(raw1*h(3)*h(8)/h(5)), q, domain=S.ZZ)
print("r=1 full normalized coefficient, factored:", S.factor(N.as_expr()))
print("r=1 coefficients through midpoint:", [N.nth(i) for i in range(13)])

# Independent r=1 check from (2.1): monic orthogonalization in the
# monomial basis, followed by three-variable Schur alternant extraction.
def partitions(n, cap):
    if n == 0:
        yield ()
    for i in range(1, min(n, cap)+1):
        for tail in partitions(n-i, i):
            yield (i,) + tail

@cache
def assignments(parts, bins):
    if not parts:
        return int(not any(bins))
    d = parts[0]
    return sum(assignments(parts[1:], bins[:i]+(v-d,)+bins[i+1:])
               for i, v in enumerate(bins) if v >= d)

parts = sorted(partitions(6, 6))
mu, lam = (4, 2), (3, 2, 1)
j = parts.index(mu)
M = S.Matrix([[assignments(rho, beta) for beta in parts]
              for rho in parts]).inv()[:j+1, :]
Z = [prod(i**v*factorial(v) for i, v in Counter(rho).items()) for rho in parts]
extract = S.zeros(1, j+1)
for perm in permutations(range(3)):
    alpha = [lam[i]+perm[i]-i for i in range(3)]
    if min(alpha) < 0:
        continue
    idx = parts.index(tuple(sorted(filter(None, alpha), reverse=True)))
    if idx <= j:
        inv = sum(perm[a] > perm[b_] for a in range(3) for b_ in range(a+1,3))
        extract[idx] += (-1)**inv

for v in [0, *range(2, 27)]:
    diag = [S.Rational(zz, prod(1+v**d+v**(2*d) for d in rho))
            for zz, rho in zip(Z, parts)]
    G = M*S.diag(*diag)*M.T
    c = (-G[:j, :j].inv()*G[:j, j]).col_join(S.ones(1, 1))
    cell = prod(sum(v**i for i in range(s)) for s in (9,8,4,3,4,3))
    assert cell*(extract*c)[0] == N.eval(v), v
print("r=1: all 26 exact Gram evaluations agree; degree bound is 25.")
```
