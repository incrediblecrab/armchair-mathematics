```python
from bisect import bisect_right
from collections import Counter
from itertools import product
import warnings
import sympy as s
from sympy.utilities.exceptions import SymPyDeprecationWarning

warnings.filterwarnings("ignore", category=SymPyDeprecationWarning)
x = s.symbols("x")
N = 30000
P = list(s.primerange(3, N + 1))
pset = set(P)
pairs = [(q, r, q*r) for i, q in enumerate(P) if q*q < N
         for r in P[i+1:bisect_right(P, N//q)]]

def eligible_count(bound):
    np = bisect_right(P, bound)
    total = 0
    for q, r, m in pairs:
        if m <= bound:
            e = (q-1)*(r-1) + 1
            total += np - 2 - int(e <= bound and e in pset and e not in (q, r))
    return total

hs = []
for d in (4, 6):
    for mid in product((-1, 0, 1), repeat=d-1):
        if mid == mid[::-1]:
            continue
        h = s.Poly.from_list([1, *mid, 1], x, domain=s.ZZ)
        if h.is_irreducible and h.count_roots() == 0:
            hs.append(h)
seed = s.Poly(x**4 + x + 1, x, domain=s.ZZ)
hs.remove(seed)
hs.insert(0, seed)
print("Odd primes, squarefree odd semiprimes:", len(P), len(pairs))
print("Eligible (p,qr) inside and outside paper box:",
      eligible_count(500), eligible_count(N) - eligible_count(500))
print("Candidate h by degree:", dict(Counter(h.degree() for h in hs)), flush=True)

def sieve_root(h):
    L = 10_000_000
    while True:
        L = int(s.nextprime(L))
        factors = h.set_modulus(L).factor_list()[1]
        roots = sorted((-int(f.TC())) % L for f, _ in factors if f.degree() == 1)
        for t in roots:
            order = int(s.n_order(t, L))
            if order > N:
                assert int(h.eval(t)) % L == 0
                return L, t, order

one = s.Poly(1, x, domain=s.ZZ)
zero = s.Poly(0, x, domain=s.ZZ)
X = s.Poly(x, x, domain=s.ZZ)

def exact_remainder(h, p, q, r):
    # Return (y^k, 1+y+...+y^(k-1)) in Z[x]/h.
    def mul(u, v):
        return (u*v).rem(h)
    def geom(y, k):
        if k == 0:
            return one, zero
        u, v = geom(y, k//2)
        u2, v2 = mul(u, u), mul(one + u, v)
        return (mul(u2, y), v2 + u2) if k % 2 else (u2, v2)

    a, b = pow(q, -1, r), pow(r, -1, q)
    assert a*q + b*r == q*r + 1
    y, z = geom(X, q)[0], geom(X, r)[0]
    # The binary cyclotomic rectangle formula; multiplying by
    # (1-x^q)(1-x^r) gives (1-x)(1-x^(qr)).
    pos = mul(geom(y, a)[1], geom(z, b)[1])
    neg = mul(geom(y, r-a)[1], geom(z, q-b)[1])
    return geom(X, p)[1] + pos - mul(X, neg)

small_F = s.Poly(s.cyclotomic_poly(11, x) + s.cyclotomic_poly(15, x), x)
assert exact_remainder(seed, 11, 3, 5) == small_F.rem(seed)

totals = Counter()
found = []
example = None
orders = []
for off in range(0, len(hs), 16):
    batch = Counter()
    for h in hs[off:off+16]:
        L, t, order = sieve_root(h)
        orders.append(order)
        if h == seed:
            print("Seed (L,t,order):", (L,t,order))
        powers = [1]
        for j in range(N):
            powers.append(powers[-1]*t % L)
        inv1 = pow(t-1, -1, L)
        lookup = {((powers[p]-1)*inv1) % L: p for p in P}
        assert len(lookup) == len(P)
        inv = {p: pow(powers[p]-1, -1, L) for p in P}
        for q, r, m in pairs:
            neg = (-(powers[m]-1)*(t-1)*inv[q]*inv[r]) % L
            p = lookup.get(neg)
            if p is None or p in (q, r) or p-1 == (q-1)*(r-1):
                continue
            box = "inside" if max(p, m) <= 500 else "outside"
            batch["modular_" + box] += 1
            R = exact_remainder(h, p, q, r)
            if R.is_zero:
                found.append((p, q, r, tuple(map(int, h.all_coeffs()))))
                batch["exact_" + box] += 1
                print("ZERO REMAINDER:", found[-1], flush=True)
            elif example is None and box == "outside":
                ell = 65537
                while all(int(c) % ell == 0 for c in R.all_coeffs()):
                    ell = int(s.nextprime(ell))
                example = (h.as_expr(), L, t, order, p, q, r, ell,
                           [int(R.nth(j)) % ell for j in range(h.degree())])
    totals.update(batch)
    print("Batch", 1+off//16, "tested", len(hs[off:off+16]), dict(batch), flush=True)

print("Total modular hits inside/outside:", totals["modular_inside"], totals["modular_outside"])
print("Total exact hits inside/outside:", totals["exact_inside"], totals["exact_outside"])
print("Order range:", min(orders), max(orders))
print("Example rejected hit (h,L,t,order,p,q,r,ell,remainder low-to-high mod ell):", example)
print("All exact hits:", found)
```
