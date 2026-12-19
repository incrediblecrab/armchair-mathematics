```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import product
import sympy as sp

x = sp.Symbol("x")
K = 1 << 48

def atanh_lower(z):
    assert 0 <= z < 1
    return sum(z**i / i for i in range(1, 32, 2))

# pi < 355/113 and log(2) = 2 atanh(1/3).
C_upper = Q(355, 113)**2 / (6 * atanh_lower(Q(1, 3)))

def cutoff(a, b, c):
    # D has as roots the six pairwise products of distinct roots of f.
    # For t > sqrt(2), its sign is the sign of t - T, where
    # T = max(r^2,s^2): the four cross-products have modulus sqrt(2).
    D = [1, -b, a*c-2, 4*b-2*a*a-c*c, 2*a*c-4, -4*b, 8]
    if sum(v * 4**(6-i) for i, v in enumerate(D)) <= 0:
        return None
    scaled = [D[i] * K**i for i in range(1, 7)]
    lo, hi = K, 4*K
    while hi-lo > 1:
        m = (lo+hi)//2
        if m*m <= 2*K*K:
            lo = m
            continue
        v = 1
        for coef in scaled:
            v = v*m + coef
        if v <= 0:
            lo = m
        else:
            hi = m
    L, U = Q(lo, K), Q(hi, K)
    # The squared radii lie in [L,U] and [2/U,2/L].
    def abs_log_radius_lower(l, u):
        assert u < 1 or l > 1, (a, b, c, l, u)
        y = u if u < 1 else l
        return atanh_lower(abs((y-1)/(y+1)))
    bound = C_upper * (1/abs_log_radius_lower(L, U)
                       + 1/abs_log_radius_lower(2/U, 2/L))
    return bound.numerator // bound.denominator

counts = Counter()
jobs = []
for a, b, c in product(range(-5, 6), range(-2, 11), range(-7, 8)):
    counts["triples"] += 1
    f = sp.Poly.from_list([1, a, b, c, 2], x, domain=sp.ZZ)
    if not f.is_irreducible:
        continue
    counts["irreducible"] += 1
    if f.intervals():
        continue
    counts["irreducible_real_root_free"] += 1
    h = cutoff(a, b, c)
    if h is not None:
        jobs.append((a, b, c, h))
print("quartic counts:", dict(counts), "admissible:", len(jobs), flush=True)

B = max(h for a, b, c, h in jobs)
print("totient cutoffs: min, max =", min(j[-1] for j in jobs), B,
      "max attained at", [j[:3] for j in jobs if j[-1] == B], flush=True)

# If j has k distinct prime divisors, phi(j) >= prod_{i<=k}(p_i-1)
# and j/phi(j) <= prod_{i<=k} p_i/(p_i-1), for the first k primes.
p, lower, ratio = 2, 1, Q(1)
while lower*(p-1) <= B:
    lower *= p-1
    ratio *= Q(p, p-1)
    p = int(sp.nextprime(p))
N = int(B*ratio)
phi = list(range(N+1))
for p in range(2, N+1):
    if phi[p] == p:
        for j in range(p, N+1, p):
            phi[j] -= phi[j]//p
indices = sorted((phi[j], j) for j in range(2, N+1) if phi[j] <= B)
print("certified index ceiling:", N, "largest eligible index:",
      max(j for d, j in indices), flush=True)

@cache
def cyclo(j):
    return sp.cyclotomic_poly(j, x, polys=True)

@cache
def tail(j):
    return tuple(map(int, cyclo(j).all_coeffs()[1:]))

def remainder(j, a, b, c):
    u, v, w, t = 1, 0, 0, 0
    for k in tail(j):
        u, v, w, t = k-2*t, u-c*t, v-b*t, w-a*t
    return (u, v, w, t)

def norm(v, a, b, c):
    def times_x(z):
        u, v, w, t = z
        return (-2*t, u-c*t, v-b*t, w-a*t)
    w = times_x(v)
    y = times_x(w)
    z = times_x(y)
    def minor(i, j, k, l):
        return (v[i]*w[j]-v[j]*w[i]) * (y[k]*z[l]-y[l]*z[k])
    return (minor(0,1,2,3) - minor(0,2,1,3) + minor(0,3,1,2)
            + minor(1,2,0,3) - minor(1,3,0,2) + minor(2,3,0,1))

stats = Counter()
hits = []
max_unit_degree = max_unit_index = 0
for a, b, c, h in jobs:
    previous = defaultdict(list)
    by_degree, units = Counter(), Counter()
    for d, j in indices:
        if d > h:
            break
        v = remainder(j, a, b, c)
        R = norm(v, a, b, c)
        assert R > 0
        stats["exact_remainders"] += 1
        stats["equal_totient_comparisons"] += by_degree[d]
        by_degree[d] += 1
        if R == 1:
            stats["unit_resultants"] += 1
            stats["equal_totient_unit_pairs"] += units[d]
            units[d] += 1
            max_unit_degree = max(max_unit_degree, d)
            max_unit_index = max(max_unit_index, j)
        for n in previous.get((d, tuple(-k for k in v)), ()):
            f = sp.Poly.from_list([1, a, b, c, 2], x, domain=sp.ZZ)
            rev = sp.Poly.from_list([2, c, b, a, 1], x, domain=sp.ZZ)
            S = cyclo(n) + cyclo(j)
            assert S.rem(f).is_zero and abs(f.resultant(cyclo(n))) == R
            C = sp.Poly(1, x, domain=sp.ZZ)
            removed = []
            for g, mult in S.factor_list()[1]:
                if g.is_cyclotomic:
                    C *= g**mult
                    removed.append((str(g.as_expr()), mult))
            residual = S.exquo(C)
            quotient = residual.exquo(f*rev)
            assert C*f*rev*quotient == S
            hit = (n, j, (a,b,c), R, removed, str(residual.as_expr()),
                   str(quotient.as_expr()))
            hits.append(hit)
            print("CERTIFIED HIT (n,m,(a,b,c),R,removed,residual,residual/(f f*)):",
                  hit, flush=True)
        previous[d, v].append(j)

print("search counts:", dict(stats))
print("largest unit-resultant totient and index:", max_unit_degree, max_unit_index)
print("number of certified hits:", len(hits))
```
