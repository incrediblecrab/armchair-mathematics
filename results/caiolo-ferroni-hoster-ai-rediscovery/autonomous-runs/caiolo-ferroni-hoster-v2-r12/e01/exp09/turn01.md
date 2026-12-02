```python
from functools import cache
from math import factorial
from fractions import Fraction
from sympy import QQ, primerange
from sympy.polys.rings import ring

R, P, A = ring("p,a", QQ)  # m = a*p

@cache
def gaussian(n, k):
    if k < 0 or k > n:
        return R.zero
    if k == 0 or k == n:
        return R.one
    return gaussian(n-1, k-1) + P**k * gaussian(n-1, k)

choose = [R.one]
for i in range(1, 7):
    choose.append(choose[-1] * (A*P - (i-1)) * QQ(1, i))

N = [sum(((-1)**i * choose[i] * gaussian(7-i, j-i)
          for i in range(j+1)), R.zero) for j in range(7)]

# Opposite-lattice flags: choose the largest subspace, then its subflag.
h = []
for mask in range(64):
    ranks = [j for j in range(1, 7) if mask & (1 << (j-1))]
    f = N[ranks[-1]] if ranks else R.one
    for lo, hi in zip(ranks, ranks[1:]):
        f = f * gaussian(hi, lo)
    h.append(f)
for bit in (1, 2, 4, 8, 16, 32):
    for mask in range(64):
        if mask & bit:
            h[mask] = h[mask] - h[mask ^ bit]

# Theorem 4.9: omitted original ranks 1,...,5 become opposite ranks 6,...,2.
g = [R.zero for _ in range(4)]
for omitted in range(64):
    if not (omitted & 1 or omitted & (omitted << 1)):
        k = omitted.bit_count()
        g[k] = g[k] + h[63 ^ omitted]

c = sum(((-A)**i * QQ(1, factorial(i)) for i in range(7)), R.zero)
for k, expected in enumerate([c, 4*c+1, 3*c+3, R.one]):
    assert max(i for i, j in g[k]) == 21-k
    top = sum((A**j * v for (i,j), v in g[k].items() if i == 21-k), R.zero)
    assert top == expected

# Each error is bounded on 0 <= a <= 1 by the coefficient l1 norm
# at each lower p-degree. Scale by 720 to do the comparisons in integers.
def scaled(v):
    n = int(v * 720)
    assert n == v * 720
    return n

def error_bound(name, poly, d, margin720):
    b = [0]*d
    for (i,j), v in poly.items():
        assert i <= d
        if i < d:
            b[i] += abs(scaled(v))
    def numerator(q):
        return sum(t*q**i for i,t in enumerate(b))
    q = 11
    while numerator(q) >= margin720*q**d:
        q += 1
    print(name, "cutoff", q, "error/margin at cutoff",
          Fraction(numerator(q), margin720*q**d))
    return q

# c decreases on [0,1] and c(1)=53/144, so 720*c >= 265.
cut = max(
    error_bound("G(0)", g[0], 21, 265),
    error_bound("cubic coefficient", g[3], 18, 720),
    error_bound("G(-p)", sum((g[k]*(-P)**k for k in range(4)), R.zero), 21, 720),
    error_bound("27G(-p/3)",
                sum((g[k]*(-P)**k*3**(3-k) for k in range(4)), R.zero), 21, 720)
)

def specialize_p(p):
    rows = []
    for poly in g:
        row = [0]*7
        for (i,j), v in poly.items():
            assert i >= j
            row[j] += scaled(v)*p**(i-j)
        rows.append(row)
    return rows

def specialize_m(rows, m):
    out = []
    for row in rows:
        t = 0
        for v in reversed(row):
            t = t*m + v
        assert t % 720 == 0
        out.append(t//720)
    return out

def disc(u,v,w,t):
    return v*v*w*w - 4*t*v**3 - 4*u*w**3 - 27*u*u*t*t + 18*u*v*w*t

print("sample (11,7), gamma ascending:", specialize_m(specialize_p(11), 7))
primes = list(primerange(11, cut))
count = nonpositive_coeff = negdisc = zerodisc = 0
signfail = [0, 0]
minimum = None
witness = None
for p in map(int, primes):
    rows = specialize_p(p)
    for m in range(7, p):
        u,v,w,t = specialize_m(rows, m)
        D = disc(u,v,w,t)
        count += 1
        nonpositive_coeff += min(u,v,w,t) <= 0
        negdisc += D < 0
        zerodisc += D == 0
        signfail[0] += u-p*v+p*p*w-p**3*t <= 0
        signfail[1] += 27*u-9*p*v+3*p*p*w-p**3*t >= 0
        if minimum is None or D < minimum[0]:
            minimum = (D,p,m)
        if D < 0 and witness is None:
            witness = (p,m,[u,v,w,t],D)
print("uniform cutoff:", cut, "finite primes:", primes, "pairs:", count)
print("nonpositive coefficient / negative discriminant / zero discriminant:",
      nonpositive_coeff, negdisc, zerodisc)
print("finite separator failure counts:", signfail)
print("minimum finite (discriminant,p,m):", minimum)
print("first counterexample (p,m,gamma,discriminant):", witness)
```
