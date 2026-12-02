```python
import signal
from collections import Counter, defaultdict
import sympy as sp

x = sp.Symbol("x")
def phi(n):
    return sp.Poly(sp.cyclotomic_poly(n, x, polys=True), x, domain="ZZ")

A, B = phi(2967), phi(1187)
S = A + B
gap = A.degree() - B.degree()
print("degrees, gap, S(1), S(-1):",
      A.degree(), B.degree(), gap, S.eval(1), S.eval(-1), flush=True)
print("possible cyclotomic orders:", sp.divisors(gap), flush=True)
assert gap == 662 and S.eval(1) % 331 and S.eval(-1) % 331
assert S.eval(1) != 0 and S.eval(-1) != 0

def certificate(D):
    Q = S.exquo(D)
    assert D * Q == S and min(D.degree(), Q.degree()) > 0
    if D.degree() > Q.degree():
        D, Q = Q, D
    print("verified S=DQ; degrees:", D.degree(), Q.degree())
    print("D coefficients, constant first:", D.all_coeffs()[::-1], flush=True)

class FactorTimeout(Exception):
    pass

def expire(*_):
    raise FactorTimeout

def direct():
    old = signal.signal(signal.SIGALRM, expire)
    signal.alarm(35)
    try:
        unit, factors = S.factor_list()
    except FactorTimeout:
        print("Direct factorization timed out; switching to autocorrelations.", flush=True)
        return False
    finally:
        signal.alarm(0)
        signal.signal(signal.SIGALRM, old)
    check = sp.Poly(unit, x, domain="ZZ")
    for f, e in factors:
        check *= f**e
    assert check == S
    print("exact ZZ factorization (unit; degree, multiplicity):",
          unit, [(f.degree(), e) for f, e in factors], flush=True)
    for f, _ in factors:
        if f.degree() < S.degree():
            certificate(f)
            break
    return True

def binomials(weights):
    exps = [0]
    for w in weights:
        exps += [i + w for i in exps]
    return Counter(exps)

def poly(coeffs):
    return sp.Poly.from_dict({(i,): a for i, a in coeffs.items()}, x, domain="ZZ")

def inward():
    F = binomials((1187, 69, 129, 989)) + binomials((3, 23, 43, 2967))
    V = binomials((1, 69, 129, 989))
    T = poly({i: (-1)**i * a for (i,), a in S.terms()})
    assert poly(F) == T * poly(V)
    N = max(F)
    assert N % 2 == 0
    mid = N // 2

    # Low half of h*h*: entry j is the coefficient at degree j.
    def corr(h):
        c = [0] * (N + 1)
        for i, a in h.items():
            for k, b in h.items():
                if i <= k:
                    c[N + i - k] += a * b
        return c

    target = corr(F)
    print("F degree, sum, squared norm, doubled positions:",
          N, sum(F.values()), target[N], sorted(i for i in F if F[i] == 2),
          flush=True)
    assert (sum(F.values()), target[N]) == (32, 38)
    allowed = (-1, 0, 1, 2)
    choices = defaultdict(list)
    for u in allowed:
        for v in allowed:
            choices[u + 2*v].append((u, v, int(u not in (0, 1)) + int(v not in (0, 1))))

    states = [({0: 2}, {0: 1}, 0, 5)]
    for j in range(1, mid):
        nxt = []
        for lo, hi, used, norm in states:
            r = target[j] - sum(a * hi.get(j-i, 0) for i, a in lo.items())
            for u, v, cost in choices[r]:
                energy = norm + u*u + v*v
                if used + cost <= 2 and energy <= 38:
                    nxt.append((lo | {j: u} if u else lo,
                                hi | {j: v} if v else hi, used + cost, energy))
        states = nxt
        if j in (69, 662, 1187, mid-1):
            print("depth, surviving prefixes:", j, len(states), flush=True)

    mates = []
    for lo, hi, used, norm in states:
        r = target[mid] - sum(a * hi.get(mid-i, 0) for i, a in lo.items())
        u, rem = divmod(r, 3)  # At the midpoint the two unknowns coincide.
        if rem or u not in allowed or norm + u*u != 38:
            continue
        if used + int(u not in (0, 1)) != 2:
            continue
        h = lo | {N-i: a for i, a in hi.items()}
        if u:
            h[mid] = u
        if sum(h.values()) == 32 and corr(h) == target:
            mates.append(h)

    assert dict(F) in mates
    print("complete normalized mates:", len(mates), flush=True)
    for h in mates:
        if h != F:
            D = S.gcd(poly({i: (-1)**i * a for i, a in h.items()}))
            print("alternative mate gcd degree:", D.degree(), flush=True)
            if 0 < D.degree() < S.degree():
                certificate(D)

if not direct():
    inward()
```
