```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import accumulate, combinations
from math import comb, factorial
from random import Random
from time import monotonic
import json
import tempfile

start = monotonic()
T = 137
ZERO = (0,) * (T + 1)

def paths(x, y):
    return comb(x + y, x) if min(x, y) >= 0 else 0

@cache
def fixed(x, off, sign):
    return tuple(sign * paths(x, t - 1 + off) for t in range(T + 1))

@cache
def free_column(j, x):
    # q = t-1-u. C(q) sums B(q') for q'<q, i.e. for starts above u.
    B = tuple(paths(x, q + j) for q in range(-16, T + 1))
    C = (0, *accumulate(B))
    return B, C

@cache
def moment(f, a, x, b, y):
    A, SA = free_column(a, x)
    B, SB = free_column(b, y)
    prefix = tuple(accumulate(v * sb - w * sa for v, sb, w, sa in zip(A, SB, B, SA)))
    first = 16 - f - 2
    return prefix[first:first + T + 1]

def evaluator(lam, mu):
    r, f = len(lam), len(mu)
    assert (r - f) % 2 == 0
    # Interleaving the fixed starts and their sinks absorbs the prescribed sign.
    order = [v for i in range(1, f + 1) for v in (-i, i)] + list(range(f + 1, r + 1))
    n = len(order)
    def table(a, b):
        if a < 0 and b < 0:
            return ZERO
        if a < 0:
            return fixed(lam[b-1] - mu[-a-1], b + a, 1)
        if b < 0:
            return fixed(lam[a-1] - mu[-b-1], a + b, -1)
        return moment(f, a, lam[a-1]-1, b, lam[b-1]-1)
    template = [[table(a, b) if j > i else ZERO for j, b in enumerate(order)]
                for i, a in enumerate(order)]
    def evaluate(t):
        A = [[v[t] for v in row] for row in template]
        prev = 1
        for k in range(0, n-2, 2):
            X, Y = A[k], A[k+1]
            p = X[k+1]
            if not p:
                raise ArithmeticError(("zero leading Pfaffian", lam, mu, t, k))
            for i in range(k+2, n-1):
                row, a, b = A[i], X[i], Y[i]
                for j in range(i+1, n):
                    row[j] = (p * row[j] - a * Y[j] + b * X[j]) // prev
            prev = p
        return A[-2][-1]
    return evaluate

@cache
def partitions(n):
    return tuple(tuple(i for i in range(n, 0, -1) if mask >> (i-1) & 1)
                 for mask in range(1 << n))

def contained(a, b):
    return len(a) <= len(b) and all(x <= y for x, y in zip(a, b))

def chain_counts(lam, mu):
    ideals = [p for p in partitions(lam[0]) if contained(mu, p) and contained(p, lam)]
    idx = {p: j for j, p in enumerate(ideals)}
    edges = defaultdict(list)
    for j, p in enumerate(ideals):
        for i in range(min(len(lam), len(p) + 1)):
            x = 1 + (p[i] if i < len(p) else 0)
            if x <= lam[i] and (i == 0 or p[i-1] > x):
                v = p[:i] + (x,) + p[i+1:]
                edges[i, x].append((j, idx[v]))
    # Each comparable pair has exactly one saturated chain adding its
    # differing cells in row-major order. One sweep therefore applies Z.
    batches = [edges[key] for key in sorted(edges)]
    dp = [0] * len(ideals)
    dp[idx[mu]] = 1
    counts = [dp[idx[lam]]]
    for _ in range(sum(lam) - sum(mu)):
        z = dp.copy()
        for batch in batches:
            for a, b in batch:
                z[b] += z[a]
        dp = [v-w for v, w in zip(z, dp)]
        counts.append(dp[idx[lam]])
    return counts

def geometry(lam, mu):
    ranks = {}
    prev = None
    connected = True
    for i, x in enumerate(lam):
        lo, hi = i + (mu[i] if i < len(mu) else 0), i + x - 1
        if lo > hi:
            continue
        if prev is not None:
            k, l, u = prev
            connected &= i == k+1 and max(l, lo) <= min(u, hi)
        for j in range(lo, hi+1):
            ranks[i, j] = 1 + max(ranks.get((i-1, j), 0), ranks.get((i, j-1), 0))
        prev = i, lo, hi
    return len(ranks), max(ranks.values()), connected

def scaled_newton(deltas, left):
    # Return coefficients in ascending order, multiplied by m!.
    m = len(deltas) - 1
    poly = [deltas[-1]]
    ratio = 1
    for k in range(m-1, -1, -1):
        ratio *= k+1
        shift = -left-k
        poly = ([shift*poly[0] + ratio*deltas[k]] +
                [poly[i-1] + shift*poly[i] for i in range(1, len(poly))] +
                [poly[-1]])
    return poly

def interpolate(ys, h):
    level = [0]*h + ys
    deltas = []
    while level:
        deltas.append(level[0])
        level = [b-a for a, b in zip(level, level[1:])]
    return scaled_newton(deltas, 1-h)

rng = Random(710)
tested = Counter()
comparisons = 0
for n in range(1, 10):
    buckets = defaultdict(list)
    for lam in partitions(n):
        if not lam or lam[0] != n:
            continue
        for mu in partitions(n):
            d = len(lam) - len(mu)
            if mu != lam and d >= 0 and d % 2 == 0 and contained(mu, lam):
                buckets[d].append((lam, mu))
    for d, group in buckets.items():
        for lam, mu in group if n <= 4 else rng.sample(group, min(5, len(group))):
            c = chain_counts(lam, mu)
            m, h, _ = geometry(lam, mu)
            ev = evaluator(lam, mu)
            ys = []
            for t in range(1, m+2):
                direct = sum(c[k]*comb(t, k) for k in range(min(t, m)+1))
                got = ev(t)
                assert got == direct, (lam, mu, t, got, direct)
                ys.append(got)
            assert interpolate(ys[:m-h+1], h) == scaled_newton(c, 0)
            comparisons += len(ys)
            tested["mixed" if mu and d else "all-fixed" if mu else "all-free"] += 1
print("Small-width Pfaffian versus strict chains:", dict(tested),
      "integer evaluations:", comparisons, flush=True)

def family(N, d):
    f = (N-d)//2
    for parts in combinations(range(1, N), f):
        mu = parts[::-1]
        lam = tuple(i for i in range(N, 0, -1) if i not in parts)
        if contained(mu, lam):
            m, h, conn = geometry(lam, mu)
            if conn:
                yield lam, mu, m, h

groups = {(N, d): list(family(N, d)) for N in (14, 16) for d in (4, 6, 8)}
print("Eligible connected shapes:", {k: len(v) for k, v in groups.items()}, flush=True)

for key, group in groups.items():
    best, ties, nd, ncoef, neval = None, 0, 0, 0, 0
    for lam, mu, m, h in group:
        if monotonic() - start > 264:
            break
        ev = evaluator(lam, mu)
        s = m-h+1
        ys = [ev(t) for t in range(1, s+1)]
        poly = interpolate(ys, h)
        den = factorial(m)
        assert ys[0] == 1 and poly[0] == 0 and sum(poly) == den and poly[-1] > 0
        # Independent derivative weights for the same interpolation nodes.
        check = sum((-1)**(t-1) * (factorial(s)//t) * comb(m, s-t) * y
                    for t, y in enumerate(ys, 1)) * factorial(h-1)
        assert check == poly[1], (lam, mu, h)
        if min(poly[1:]) < 0:
            c = chain_counts(lam, mu)
            assert scaled_newton(c, 0) == poly
            signed = sum(Fraction((-1)**(k-1)*v, k) for k, v in enumerate(c) if k)
            assert signed == Fraction(poly[1], den)
            bad = next(j for j, v in enumerate(poly) if v < 0)
            with tempfile.NamedTemporaryFile(mode="w", dir=".", prefix="shifted-certificate-",
                                             suffix=".json", delete=False) as out:
                json.dump(dict(lam=lam, mu=mu, chains=c, degree=bad,
                               coefficient=str(Fraction(poly[bad], den))), out)
            print("VERIFIED NEGATIVE", lam, mu, bad, Fraction(poly[bad], den),
                  "linear", signed, "certificate", out.name, "c_k", c, flush=True)
            raise SystemExit
        lin = Fraction(poly[1], den)
        if best is None or lin < best:
            best, ties = lin, 1
            witness = (lam, mu, m, h, ys[:3])
        elif lin == best:
            ties += 1
        nd += 1
        ncoef += sum(v > 0 for v in poly[1:])
        neval += len(ys)
    print("N,d", key, "completed", nd, "/", len(group),
          "strictly positive coefficients", ncoef,
          "total positive-degree coefficients", sum(row[2] for row in group[:nd]),
          "Pfaffians", neval, "minimum linear", best, "ties", ties,
          "first minimizer (lambda,mu,m,h,Omega(1..3))", witness if nd else None,
          "elapsed", round(monotonic()-start, 1), flush=True)
    if nd < len(group):
        break
```
