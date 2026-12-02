```python
from functools import cache
from itertools import combinations_with_replacement
from math import prod
import sympy as s

q = s.symbols("q")
P = lambda e: s.Poly(e, q, domain=s.ZZ)
zero, one = P(0), P(1)

@cache
def gaussian(d, k):
    if not 0 <= k <= d:
        return zero
    if k == 0 or k == d:
        return one
    return gaussian(d-1, k-1) + P(q**k)*gaussian(d-1, k)

# Each pair represents the constant and linear coefficients in n.
flags = []
for mask in range(32):
    ranks = [i+1 for i in range(5) if mask & (1 << i)]
    f = [zero, zero]
    for a in combinations_with_replacement(range(3), len(ranks)):
        b = [0] + [t-j for t, j in zip(ranks, a)]
        if any(not u <= v <= 5 for u, v in zip(b, b[1:])):
            continue
        w = prod((gaussian(5-u, v-u) for u, v in zip(b, b[1:])), start=one)
        f[int(1 in a)] += w
    flags.append(f)

beta = [row[:] for row in flags]
for bit in (1, 2, 4, 8, 16):
    for m in range(32):
        if m & bit:
            for j in (0, 1):
                beta[m][j] -= beta[m ^ bit][j]

g = [[zero, zero] for _ in range(3)]
for S in range(16):
    if not (S & (S << 1)):
        for j in (0, 1):
            g[S.bit_count()][j] += beta[31 ^ S][j]

for k, (u, v) in enumerate(g):
    print("gamma", k, ": value at n=3 =", s.factor((u+3*v).as_expr()),
          "; slope =", s.factor(v.as_expr()))

h = [u+3*v for u, v in g]
v = [v for u, v in g]
# Delta = A*(n-3)^2 + B*(n-3) + C.
A = v[1]**2 - 4*v[0]*v[2]
B = 2*h[1]*v[1] - 4*(h[0]*v[2]+h[2]*v[0])
C = h[1]**2 - 4*h[0]*h[2]
zbal = P(q**2-2)
balanced = A*zbal**2+B*zbal+C

def describe(label, p):
    if p.is_zero:
        print(label, "= 0")
        return
    print(label, "degree", p.degree(), "value at 2", p.eval(2),
          "min coeff (unshifted nonzero / shifted all)",
          min(p.coeffs()), min(p.shift(2).all_coeffs()),
          "leading coefficient", p.LC())
    if min(p.shift(2).all_coeffs()) < 0:
        print("  real roots in [2,infinity):",
              p.intervals(inf=2, eps=s.Rational(1,1000)))

describe("balanced", balanced)
for label, p in zip(("A", "B", "C"), (A, B, C)):
    describe(label, p)
if min(B.shift(2).all_coeffs()) < 0:
    describe("4AC-B^2", 4*A*C-B**2)

def candidate(Q):
    a, b, c = map(int, (A.eval(Q), B.eval(Q), C.eval(Q)))
    val = lambda z: (a*z+b)*z+c
    if a > 0:
        z = max(0, (-b)//(2*a))
        z = min((z, z+1), key=val)
    elif a < 0 or b < 0:
        z = 0
        while val(z) >= 0:
            z = max(1, 2*z)
    else:
        z = 0
    return z+3, val(z)

for Q in (2, 3, 4, 5, 7, 8, 9):
    print("q =", Q, "balanced gamma =", [(u+(Q*Q+1)*w).eval(Q) for u,w in g],
          "balanced Delta =", balanced.eval(Q),
          "(n, Delta) at integer minimum or negative witness =", candidate(Q))

powers = sorted({int(p)**k for p in s.primerange(2, 300) for k in range(1, 65)
                 if int(p)**k <= 2**64})
for Q in powers:
    N, D = candidate(Q)
    if D < 0:
        gam = [(u+N*w).eval(Q) for u,w in g]
        x = s.symbols("x")
        H = sum(c*x**k*(1+x)**(5-2*k) for k,c in enumerate(gam))
        print("WITNESS", Q, N, gam, D, s.expand(H))
        break
else:
    print("No negative witness for any n>=3 at the", len(powers), "tested prime powers.")
```
