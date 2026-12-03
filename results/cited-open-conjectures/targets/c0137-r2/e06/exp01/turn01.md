```python
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
import sympy as s

x = s.symbols("x")
K = 1 << 24

# For j>1 and |z|<=1/2, the Mobius product gives a continuous argument
# bounded by sum_d asin(2^-d) <= (pi/3) sum_d 2^-d = pi/3.
# Thus Re Phi_j(z)>0 there. Also no sum under consideration has a real
# root: only Phi_2 can be negative, at x=-t<-1. For j>2 pairing conjugate
# roots gives Phi_j(-t) >= t^(phi(j)/2) Phi_j(-1) >= t.
#
# Consequently a quartic unit factor has constant +1 and two conjugate
# pairs of radii r,1/r with 1<r<2 (r=1 would make it reciprocal).
# Writing the quadratic factors with middle coefficients -2r cos(u)
# and -2/r cos(v) gives |a|,|c|<5 and -2<b<33/4, without a guessed box.

def resolvent_sign(k, a, b, c):
    # For q=k/K, evaluate the cubic resolvent at q^2+q^-2.
    # Its three roots are pair-product sums: r^2+r^-2, and two in [-2,2].
    u, v = k**4 + K**4, k*k*K*K
    return ((u - b*v)*u + (a*c-4)*v*v)*u + (4*b-a*a-c*c)*v**3

def ceil(t):
    return -(-t.numerator // t.denominator)

stages = Counter()
jobs = []
for a in range(-4, 5):
    for b in range(-1, 9):
        for c in range(-4, 5):
            stages["coefficient box"] += 1
            if a == c:
                continue
            stages["nonreciprocal"] += 1
            f = s.Poly.from_list([1, a, b, c, 1], x, domain=s.ZZ)
            if f.count_roots(-s.oo, s.oo):
                continue
            stages["no real roots"] += 1
            assert f.is_irreducible  # Reducible here would mean two reciprocal quadratics.
            if resolvent_sign(2*K, a, b, c) <= 0:
                continue
            lo, hi = K, 2*K
            assert resolvent_sign(lo, a, b, c) < 0
            while hi-lo > 1:
                mid = (hi+lo)//2
                if resolvent_sign(mid, a, b, c) <= 0:
                    lo = mid
                else:
                    hi = mid
            assert K < lo and resolvent_sign(lo, a, b, c) <= 0 < resolvent_sign(hi, a, b, c)
            q = F(lo, K)
            L = 2*(q-1)/(q+1)  # certified lower bound for log r
            # All four rho=1/r and log M=2 log r. The first bound is E/log M.
            # A second valid error bound per root is
            # sum_{k>=1} 1/[k(r^k-1)] <= sum 1/k^2 / log r < 5/(3 log r).
            B = min(2*q/((q-1)**2*L), F(10, 3)/L**2)
            jobs.append((a, b, c, ceil(B), ceil(4*B), lo, hi))
stages["certified 1<r<2"] = len(jobs)
print("quartic enumeration:", dict(stages), flush=True)

cap = max(j[4] for j in jobs)
primes = list(map(int, s.primerange(2, cap+2)))
degrees = {}
def inverse_totients(n, t, start):
    if n > 1:
        assert n not in degrees
        degrees[n] = t
    for i in range(start, len(primes)):
        p = primes[i]
        m, u = n*p, t*(p-1)
        if u > cap:
            break
        while u <= cap:
            inverse_totients(m, u, i+1)
            m *= p
            u *= p
inverse_totients(1, 1, 0)
rows = sorted((t, n) for n, t in degrees.items())
ts = [t for t, n in rows]
parents = {}
for t, n in rows:
    pp = []
    for p, e in s.factorint(n).items():
        m = n
        for _ in range(e):
            m //= p
            if m > 1 and degrees[m] < t:
                pp.append(m)
    parents[n] = pp
print("max ordinary/exceptional totient bounds:", max(j[3] for j in jobs), cap,
      "; inverse-totient indices:", len(rows), "; maximum index:", max(degrees),
      flush=True)

@lru_cache(None)
def coeffs(n):
    return tuple(map(int, s.cyclotomic_poly(n, x, polys=True).all_coeffs()))

def neg(r):
    return tuple(-v for v in r)

def certificate(a, b, c, n, m):
    f = s.Poly.from_list([1, a, b, c, 1], x, domain=s.ZZ)
    S = s.cyclotomic_poly(n, x, polys=True) + s.cyclotomic_poly(m, x, polys=True)
    delta = abs(degrees[n] - degrees[m])
    C = S.gcd(s.Poly(x**delta-1, x, domain=s.ZZ))
    H = S.exquo(C)
    Q = H.exquo(f)
    assert Q.degree() > 0 and abs(Q.TC()) == 2
    print("COUNTEREXAMPLE:", (n, m), "quartic:", f.as_expr(), "delta:", delta,
          "cyclotomic gcd:", C.as_expr(), "residual factorization:", H.factor_list(),
          flush=True)

stats = Counter()
hardest = []
for a, b, c, ordinary, exceptional, lo, hi in jobs:
    cache = {}
    def residue(n):
        if n not in cache:
            u = v = w = z = 0
            for h in coeffs(n):
                u, v, w, z = h-z, u-c*z, v-b*z, w-a*z
            cache[n] = (u, v, w, z)
        return cache[n]

    seen = defaultdict(list)
    split = bisect_right(ts, ordinary)
    ordinary_pairs = extra_pairs = 0
    for t, n in rows[:split]:
        rn = residue(n)
        ordinary_pairs += bisect_left(ts, t)
        for m in seen.get(neg(rn), ()):
            if degrees[m] != t:
                stats["collisions"] += 1
                certificate(a, b, c, n, m)
        seen[rn].append(n)

    # Above the ordinary cutoff, only n/m a prime power can work,
    # and then the numerically larger index has the larger totient.
    for t, n in rows[split:bisect_right(ts, exceptional)]:
        if parents[n]:
            target = neg(residue(n))
            for m in parents[n]:
                extra_pairs += 1
                if residue(m) == target:
                    stats["collisions"] += 1
                    certificate(a, b, c, n, m)

    stats["ordinary-window unequal-degree pairs, summed over f"] += ordinary_pairs
    stats["additional prime-power-ratio pairs, summed over f"] += extra_pairs
    stats["exact quartic residues"] += len(cache)
    hardest.append((exceptional, ordinary, (a, b, c), (lo, hi), len(cache),
                    ordinary_pairs, extra_pairs))

print("totals:", dict(stats), "exact collisions:", stats["collisions"])
print("largest cutoff cases (bounds, coefficients, radius numerators over", K,
      ", residues, ordinary pairs, extra pairs):", sorted(hardest, reverse=True)[:4])
```
