```python
from functools import cache
from math import prod
import sympy as s

q = s.symbols("q")
P = lambda e: s.Poly(e, q, domain=s.ZZ)
zero, one, Q = P(0), P(1), P(q)

@cache
def G(n, r):
    if r < 0 or r > n:
        return zero
    if r == 0:
        return one
    return G(n-1, r-1) + Q**r * G(n-1, r)

# Each pair represents a polynomial A(q) + (k-2) B(q).
flags = []
for T in range(32):
    d = [0] + [6-i for i in range(5, 0, -1) if T & (1 << (i-1))] + [6]
    gaps = [(a, b-a) for a, b in zip(d, d[1:])]
    N = prod((G(6-a, g) for a, g in gaps), start=one)
    jumps = sum((Q**(2*a)*G(g, 2) for a, g in gaps), zero)
    J = (N*jumps).exquo(G(6, 2))
    B = (N-J).exquo(Q+one)
    flags.append((J+2*B, B))

# Boolean Möbius inversion gives the flag h-vector.
h = [list(pair) for pair in flags]
for bit in (1, 2, 4, 8, 16):
    for T in range(32):
        if T & bit:
            for j in (0, 1):
                h[T][j] -= h[T ^ bit][j]

# Theorem 4.9: stable subsets of [4], complemented in [5].
gamma = [[zero, zero] for _ in range(3)]
for S in range(16):
    if not (S & (S << 1)):
        for j in (0, 1):
            gamma[S.bit_count()][j] += h[31 ^ S][j]

(a,b), (c,d), (e,f) = gamma
D = [c*c-4*a*e, 2*c*d-4*(a*f+b*e), d*d-4*b*f]
for i, (A, B) in enumerate(gamma):
    print("gamma", i, "at k=2:", s.factor(A.as_expr()), "slope:", s.factor(B.as_expr()))

# D[j] multiplies (k-2)^j. Strip powers of q before the sign test.
for j, F in enumerate(D):
    if F.is_zero:
        print("D", j, "= 0")
        continue
    v = min(m[0] for m in F.monoms())
    R = F.exquo(Q**v)
    print("D", j, "power of q:", v, "remaining coefficients low to high:",
          R.all_coeffs()[::-1])
    C = R.shift(2).all_coeffs()
    print("  after q=u+2: minimum coefficient", min(C), "constant", C[-1])

def minimum(p):
    C, B, A = (int(F.eval(p)) for F in D)
    ts = {0, p-2}
    if A > 0 and 0 < -B < 2*A*(p-2):
        t = (-B)//(2*A)
        ts.update((t, t+1))
    value, k = min((C+B*t+A*t*t, t+2) for t in ts)
    return k, value

for p in (2, 3, 5, 7, 11, 101):
    print("q, minimizing k, minimum Delta:", p, *minimum(p))

if not all(F.is_zero or min(F.shift(2).all_coeffs()) >= 0 for F in D):
    for p in s.primerange(2, 10001):
        k, value = minimum(p)
        if value < 0:
            print("COUNTEREXAMPLE q,k,Delta,gamma:", p, k, value,
                  [int(A.eval(p)+(k-2)*B.eval(p)) for A, B in gamma])
            break
    else:
        print("No negative minimum for primes through 10000.")
```
