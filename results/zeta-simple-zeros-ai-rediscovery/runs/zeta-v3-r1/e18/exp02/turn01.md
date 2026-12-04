```python
from itertools import combinations
from math import gcd, isqrt, prod
import sympy as sp
from mpmath import iv

# Jets in the order (value, ∂a, ∂b, ∂a∂b).
ZERO = (0, 0, 0, 0)
ONE = (1, 0, 0, 0)

def add(x, y):
    return tuple(i + j for i, j in zip(x, y))

def scale(c, x):
    return tuple(c * i for i in x)

def mul(x, y):
    v, a, b, d = x
    w, e, f, g = y
    return (v*w, a*w + v*e, b*w + v*f, d*w + a*f + b*e + v*g)

def block(primes, K, local):
    C = [[ZERO for _ in range(K+1)] for _ in range(K+1)]
    C[0][0] = ONE
    for p in primes:
        left, right, common = local(p)
        # Induction step: multiply by 1 + left X + right Y + common XY.
        # Descending indices read only coefficients from before this prime.
        # Discarded degrees cannot decrease in any subsequent multiplication.
        for i in range(K, -1, -1):
            for j in range(K, -1, -1):
                t = C[i][j]
                if i:
                    t = add(t, mul(left, C[i-1][j]))
                if j:
                    t = add(t, mul(right, C[i][j-1]))
                if i and j:
                    t = add(t, scale(common, C[i-1][j-1]))
                C[i][j] = t
    out = ZERO
    for row in C:
        for t in row:
            out = add(out, t)
    return out

P = (2, 3, 5, 7)
K = 2
Q = sp.Rational
logs = dict(zip(P, sp.symbols("l2 l3 l5 l7")))

def exact_local(p, a, b):
    x, y = -Q(1, p**(1+b)), -Q(1, p**(1+a))
    return (x, 0, -logs[p]*x, 0), (y, -logs[p]*y, 0, 0), Q(1, p)

def direct(a, b):
    # Independent enumeration of the integer pairs, using their actual gcd.
    indices = [(prod(s), (-1)**k)
               for k in range(K+1) for s in combinations(P, k)]
    def log_squarefree(n):
        return sum(logs[p] for p in P if n % p == 0)
    out = ZERO
    for h, ch in indices:
        for k, ck in indices:
            g = gcd(h, k)
            w = ch*ck*Q(g**(1+a+b), h**(1+b)*k**(1+a))
            A, B = -log_squarefree(k//g), -log_squarefree(h//g)
            out = add(out, (w, w*A, w*B, w*A*B))
    return out

for a, b in [(0, 0), (1, 2)]:
    via_dp = block(P, K, lambda p: exact_local(p, a, b))
    independently = direct(a, b)
    assert all(sp.expand(x-y) == 0 for x, y in zip(via_dp, independently))
    print("Exact four-jet agrees on all 121 divisor pairs at", (a, b))
    print("D =", via_dp[0])
    if a == b == 0:
        assert via_dp[0] == Q(1, 3)
        print("mixed derivative =", sp.expand(via_dp[3]))

# Finite-height diagnostic including BOTH pole main terms. This is not a
# zeta-moment estimate. Use interval arithmetic, with scaled shifts a,b.
iv.dps = 30

def scaled_diagonal(log2T, s):
    L = log2T * iv.log(2)
    U, j, out = 2**(log2T//16), 0, ONE
    while U >= 2:
        V = isqrt(U)
        def local(p):
            t = iv.log(p) / L
            x = -iv.exp(-s*t) / p
            return (x, 0, -t*x, 0), (x, -t*x, 0, 0), iv.mpf(1)/p
        out = mul(out, block(map(int, sp.primerange(V+1, U+1)), j+2, local))
        U, j = V, j+1
    return scale(L, out)

for log2T in (64, 128, 256):
    # At a=b=-1 differentiate
    # L [D(a/L,b/L) - exp(-a-b) D(-b/L,-a/L)] / (a+b).
    minus = scaled_diagonal(log2T, -1)
    v, a, b, d = scaled_diagonal(log2T, 1)
    dual = (v, -b, -a, d)
    s = iv.mpf(-2)
    e = iv.exp(-s)
    M = mul(add(minus, scale(-1, mul((e, -e, -e, e), dual))),
            (1/s, -1/s**2, -1/s**2, 2/s**3))
    c = iv.mpf(21)/20
    print("log2 T =", log2T, "  L*D(-1/L,-1/L) =", minus[0])
    print("affine pole moment / exp(1) =",
          (M[0] + c*(M[1]+M[2]) + c*c*M[3]) / iv.exp(1))
    if M[3] > 0:
        print("minimum over all real affine slopes, divided by exp(1) =",
              (M[0] - (M[1]+M[2])**2/(4*M[3])) / iv.exp(1))
```
