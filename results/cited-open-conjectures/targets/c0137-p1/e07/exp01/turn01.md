```python
from itertools import product
from collections import Counter, defaultdict
from math import comb, isqrt, prod
import numpy as np
import sympy as sp

x = sp.Symbol("x")
Q, h, V = 1 << 42, 1 << 17, 1 << 20

def root_certificate(f):
    # Floating point only proposes centers. All disk and modulus tests are integer tests.
    d = len(f) - 1
    centers = [(round(float(z.real)*Q), round(float(z.imag)*Q))
               for z in np.roots(f)]
    R = 2 + max(map(abs, f))
    B = sum(abs(f[d-i])*comb(i, 2)*R**(i-2) for i in range(2, d+1))
    H = A = 0
    intervals = []
    for k, (a, b) in enumerate(centers):
        assert all((a-c)**2 + (b-e)**2 > 4*h*h for c, e in centers[:k])
        u = isqrt(a*a+b*b)
        L, U = u-h, u+1+h
        assert U <= R*Q
        fr, fi, gr, gi = 1, 0, 0, 0
        for j, t in enumerate(f[1:], 1):
            gr, gi = gr*a-gi*b+fr, gr*b+gi*a+fi
            fr, fi = fr*a-fi*b+t*(Q**j), fr*b+fi*a
        # Rouche against the linear Taylor term on |z-center|=h/Q.
        assert abs(fr)+abs(fi)+h*h*(Q**(d-2))*B < h*max(abs(gr), abs(gi))
        assert U < Q or L > Q
        if U < Q:
            num, den = Q-U, Q
        else:
            num, den = L-Q, L
            A += V*num//den
        # -log r >= num/den. The log-product loss is at most
        # sum_{l>=1} 1/[l(exp(l*(-log r))-1)] < 2/(-log r),
        # using sum_{l>1} l^-2 < sum_{l>1} 1/[l(l-1)] = 1.
        H += (2*den+num-1)//num
        intervals.append((L, U))
    assert A > 0
    return H, A, sorted(intervals)

def cutoff(d, H, A):
    # C >= exp(-H), log M >= A/V. At a passing K, the
    # logarithmic lower bound beats d*log(2K^2) and grows faster thereafter.
    def passes(K):
        e = (K-1).bit_length()
        return (10*(A*K-H*V) > 7*d*(1+2*e)*V and A*K > 2*d*V)
    hi = 1
    while not passes(hi):
        hi *= 2
    lo = 0
    while hi-lo > 1:
        mid = (hi+lo)//2
        if passes(mid):
            hi = mid
        else:
            lo = mid
    assert passes(hi)
    return hi-1

def index_bound(D):
    # n <= 2D^2; bound n/phi(n) using the first primes up to the
    # maximum possible number of distinct prime factors.
    a = b = 1
    for p in sp.primerange(2, 100):
        p = int(p)
        if a*p > 2*D*D:
            return D*a//b
        a *= p
        b *= p-1
    raise ArithmeticError("primorial table exhausted")

rows = []
tallies = Counter()
for a, b, c in product(range(-4, 5), range(-8, 9), range(-4, 5)):
    f = (1, a, b, c, 1)
    tallies["box"] += 1
    if a == c:
        continue
    P = sp.Poly.from_list(f, x, domain=sp.ZZ)
    if P.count_roots(-sp.oo, sp.oo):
        continue
    assert P.is_irreducible
    H, A, disks = root_certificate(f)
    D = cutoff(4, H, A)
    rows.append((D, f, H, A, disks))
    tallies["certified"] += 1

Dmax = max(row[0] for row in rows)
N = index_bound(Dmax)
phi = list(range(N+1))
for p in range(2, N+1):
    if phi[p] == p:
        for j in range(p, N+1, p):
            phi[j] -= phi[j]//p
indices = [n for n in range(2, N+1) if phi[n] <= Dmax]
T = 257
vals = {1: T-1}
for n in indices:
    den = prod(vals[int(j)] for j in sp.divisors(n)[:-1])
    vals[n], rem = divmod(T**n-1, den)
    assert rem == 0

hits = []
hist = Counter()
for D, f, H, A, disks in rows:
    hist[(D//50)*50] += 1
    mod = 0
    for c in f:
        mod = mod*T+c
    mod = abs(mod)
    assert mod > 1
    seen = defaultdict(list)
    for n in indices:
        if phi[n] > D:
            continue
        tallies["eligible (F,n)"] += 1
        v = vals[n] % mod
        for m in seen.get((-v) % mod, ()):
            if phi[m] == phi[n] or max(phi[m], phi[n]) < 4:
                continue
            tallies["evaluation collisions"] += 1
            P = sp.Poly.from_list(f, x, domain=sp.ZZ)
            S = sp.cyclotomic_poly(n, x, polys=True) + sp.cyclotomic_poly(m, x, polys=True)
            if S.rem(P).is_zero:
                content, factors = S.factor_list()
                hits.append((m, n, f, content,
                             [(str(g.as_expr()), e, bool(g.is_cyclotomic)) for g, e in factors]))
        seen[v].append(n)

print("quartic counts:", dict(tallies))
print("certified D maxima, histogram by bins of 50:", Dmax, sorted(hist.items()))
print("index sieve endpoint, eligible indices, largest eligible index:", N, len(indices), max(indices))
print("worst row (D, descending F, H, A, root-modulus intervals with denominator 2^42):", max(rows))
print("exact hits:", hits)
```
