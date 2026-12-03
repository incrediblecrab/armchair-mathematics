```python
from collections import Counter
from itertools import product
from math import gcd, isqrt
import numpy as np
from sympy import divisors, factorint, kronecker_symbol

def norm(v):
    return sum(x*x for x in v)

V = list(product(range(5), repeat=3))
lines = [a for a in V if norm(a) % 5 in (1, 4) and next(x for x in a if x) == 1]
shell = [v for v in V if norm(v) % 5 == 2]
inc = Counter(sum(sum(x*y for x, y in zip(v, a)) % 5 == 0 for a in lines) for v in shell)
print("normal lines, axes, shell size, incidence histogram:", len(lines),
      sum(a.count(0) == 2 for a in lines), len(shell), dict(inc))
assert len(lines) == 15 and inc == {3: 20}

B = 2 * (50 * (2+1) * (5+1) // (2*5)) // 12
seeds = (1, 2, 22, 42, 62)
T = max(seeds) * B**2
u = np.arange(-isqrt(T), isqrt(T)+1, dtype=np.int64)
uv2 = u[:, None]**2 + u[None, :]**2
uv5 = (u[:, None] + u[None, :]) % 5
pair = np.array([np.bincount(uv2[(uv5 == c) & (uv2 <= T)], minlength=T+1)
                 for c in range(5)])
r2 = pair.sum(axis=0)
rf, rg, r3 = np.zeros((3, T+1), dtype=np.int64)
for w in range(-isqrt(T), isqrt(T)+1):
    j = w*w
    r3[j:] += r2[:T+1-j]
    rg[j:] += pair[(-2*w) % 5, :T+1-j]
    if w % 5 == 0:
        rf[j:] += r2[:T+1-j]
d = rf-rg
assert np.array_equal(5*rf[2::20], (r3+4*d)[2::20])

def lift4(s, k):
    return sum(int(kronecker_symbol(-s, j)) * int(d[s*(k//j)**2])
               for j in divisors(k) if gcd(j, 10) == 1)

# Independent quaternary coefficient certificate. Completing the squares
# bounds each coordinate in absolute value by 6 for either form at norm <=15.
qa, qb = [0]*(B+1), [0]*(B+1)
for x, y, z, w in product(range(-6, 7), repeat=4):
    a = x*x+y*y+25*z*z+13*w*w+x*w+y*w+25*z*w
    b = 3*x*x+3*y*y+5*z*z+5*w*w+3*x*z-x*w-y*z-3*y*w
    if a <= B:
        qa[a] += 1
    if b <= B:
        qb[b] += 1

# Elliptic-curve Euler coefficients, including the two bad primes:
# counting the singular Weierstrass fibers gives a_2 and a_5 as well.
def ap(p):
    affine = sum((y*y+x*y+y-x**3-x*x+3*x-1) % p == 0
                 for x, y in product(range(p), repeat=2))
    return p-affine

def an(n):
    v = 1
    for p, e in factorint(n).items():
        a = ap(p)
        last, cur = 1, a
        for _ in range(2, e+1):
            last, cur = cur, a*cur-(0 if p in (2, 5) else p*last)
        v *= cur
    return v

F = [an(k) for k in range(1, B+1)]
assert [qa[k]-qb[k] for k in range(1, B+1)] == [4*a for a in F]
print("weight 2 level 50 Sturm bound:", B)
print("E=[1,1,1,-3,1], coefficients a(1)..a(B):", F)
print("quadratic twist by 5:", [int(kronecker_symbol(5, k))*a for k, a in enumerate(F, 1)])
for s in seeds:
    v = [lift4(s, k) for k in range(1, B+1)]
    assert v == [int(d[s])*a for a in F]
    print("s, rf, rg, r3, d, Sh_s(theta_f-theta_g) multiplier:",
          s, int(rf[s]), int(rg[s]), int(r3[s]), int(d[s]), v[0])

# Unary criterion: 4*c^2*j | 100, primitive odd conductor c>1.
opts = [(c,j) for c in range(2, 6) for j in range(1, 26) if 100 % (4*c*c*j) == 0]
print("unary (conductor, shift) before character test:", opts,
      "; eta(11)=eta(1)=1 but (-4/11) =", kronecker_symbol(-4, 11))

hits = [((t-2)//20, t) for t in range(2, T+1, 20) if 4*d[t] == -r3[t]]
print("equalities through t =", T, ":", hits)
for n, t in hits:
    print("complete slice factorizations at n =", n, ":",
          [(w, factorint(t-25*w*w)) for w in range(isqrt(t)//5+1)])
```
