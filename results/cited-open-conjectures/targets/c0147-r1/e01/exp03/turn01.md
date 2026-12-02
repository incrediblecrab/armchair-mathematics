```python
from collections import Counter
from functools import cache
from itertools import accumulate, islice, permutations
from math import comb, factorial, prod

import numpy as np
import sympy as S

mu = (4, 3, 2)
targets = [(3, 2, 2, 1, 1), (3, 3, 1, 1, 1), (2, 2, 2, 2, 1)]
n = sum(mu)
q, t, x = S.symbols("q t x")

def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n, cap), 0, -1):
        for tail in partitions(n-a, a):
            yield (a,) + tail

parts = list(partitions(n, n))
cells = [(h, j) for h in reversed(range(len(mu))) for j in range(mu[h])]
index = {c: u for u, c in enumerate(cells)}
legs = [sum(v > j for v in mu[h+1:]) for h, j in cells]
south = [index.get((h-1, j)) for h, j in cells]
triples = [(u, index[h, l], south[u]) for u, (h, j) in enumerate(cells)
           for l in range(j+1, mu[h])]
I = len(triples)
M = sum(h*v for h, v in enumerate(mu))
assert (I, M) == (10, 7)

# (2.3): a standard filling gives one filling of specified content iff
# every inverse descent of its reading word is a cut of that content.
hist = np.zeros((1 << (n-1), I+1, M+1), dtype=np.int64)
perms = permutations(range(n))
while chunk := list(islice(perms, 16384)):
    a = np.array(chunk, dtype=np.int16)
    pos = np.argsort(a, axis=1)
    mask = (pos[:, :-1] > pos[:, 1:]).astype(np.int32) @ (1 << np.arange(n-1, dtype=np.int32))
    inv = np.zeros(len(a), dtype=np.int16)
    maj = np.zeros_like(inv)
    for u, v, w in triples:
        inv += a[:, u] > a[:, v]
        if w is not None:
            inv += a[:, v] > a[:, w]
            inv -= a[:, u] > a[:, w]
    for u, w in enumerate(south):
        if w is not None:
            maj += (legs[u]+1) * (a[:, u] > a[:, w])
    assert inv.min() >= 0 and inv.max() <= I and maj.max() <= M
    ids = (mask*(I+1) + inv)*(M+1) + maj
    hist += np.bincount(ids, minlength=hist.size).reshape(hist.shape)

H = []
for nu in parts:
    cuts = sum(1 << (a-1) for a in accumulate(nu[:-1]))
    row = hist[[m for m in range(1 << (n-1)) if m & ~cuts == 0]].sum(axis=0)
    assert int(row.sum()) == factorial(n) // prod(map(factorial, nu))
    H.append(row.ravel().tolist())

# A[nu,tau] = [m_nu]p_tau: assign the labelled parts of tau to bins.
@cache
def assign(tau, bins):
    if not tau:
        return int(not any(bins))
    r = tau[0]
    return sum(assign(tau[1:], tuple(sorted(bins[:i]+(b-r,)+bins[i+1:], reverse=True)))
               for i, b in enumerate(bins) if b >= r)

A = S.Matrix([[assign(tau, nu) for tau in parts] for nu in parts])
den = factorial(n)
P = den * A.inv() * S.Matrix(H)
assert all(z.is_Integer for z in P)
P = [[int(z) for z in row] for row in P.tolist()]

# [s_lambda]p_tau by removing rim hooks in beta-number coordinates.
@cache
def character(beta, tau):
    if not tau:
        return int(beta == tuple(reversed(range(len(beta)))))
    total = 0
    for i, old in enumerate(beta):
        new = old - tau[0]
        if new < 0 or new in beta:
            continue
        sign = (-1)**sum(new < z < old for z in beta)
        nxt = tuple(sorted(beta[:i]+(new,)+beta[i+1:], reverse=True))
        total += sign * character(nxt, tau[1:])
    return total

def numerator(lam):
    beta = tuple(v+len(lam)-1-i for i, v in enumerate(lam))
    out = Counter()
    for tau, row in zip(parts, P):
        chi = character(beta, tau)
        if not chi:
            continue
        # (2.4) sends p_tau to p_tau * product_r(1-t^r).
        u = [1]
        for r in tau:
            u = [(u[h] if h < len(u) else 0) - (u[h-r] if h >= r else 0)
                 for h in range(len(u)+r)]
        for col, val in enumerate(row):
            if val:
                i, maj = divmod(col, M+1)
                for h, c in enumerate(u):
                    out[i, M-maj+h] += chi*val*c
    assert all(v % den == 0 for v in out.values())
    return {ij: v//den for ij, v in out.items() if v}

def expr(B):
    return sum(v*q**i*t**j for (i, j), v in B.items())

cell_product = prod(1-q**(mu[h]-j-1)*t**(legs[u]+1)
                    for u, (h, j) in enumerate(cells))
assert S.Poly(expr(numerator(mu))-cell_product, q, t).is_zero
print("Diagonal control: recovered the full bivariate cell product.")

fall = [S.Poly(1, x, domain=S.ZZ)]
for a in range(8):
    fall.append(fall[-1]*S.Poly(x-a, x, domain=S.ZZ))

for lam in targets:
    B = numerator(lam)
    if not B:
        print(lam, "B=0")
        continue
    E = expr(B)
    assert S.Poly(E.subs(t, q), q).is_zero
    W = max(i for i, j in B)
    K = 2*W+1
    layers = sorted({j for i, j in B})
    print("\nlambda =", lam, "W =", W, "layers =", layers, "terms =", len(B))
    print("B =", S.factor(E), flush=True)

    def coeff(k, d):
        return sum(b*comb(8+d-i-k*j, 8) for (i, j), b in B.items() if i+k*j <= d)

    def witness(k, d):
        sums = {j: sum(b*comb(8+d-i-k*j, 8) for (i, h), b in B.items()
                       if h == j and i+k*j <= d) for j in layers}
        print("NEGATIVE CERTIFICATE:", mu, lam, "k =", k, "d =", d,
              "coefficient =", coeff(k, d), "layer contributions =", sums, flush=True)

    small_count = small_zero = small_neg = 0
    small_pos = None
    for k in range(1, K):
        ds = sorted({m*k+r for m in layers for r in range(-W, W+1) if m*k+r >= 0})
        for d in ds:
            v = coeff(k, d)
            small_count += 1
            small_zero += v == 0
            if v < 0:
                if not small_neg:
                    witness(k, d)
                small_neg += 1
            if v > 0 and (small_pos is None or v < small_pos[0]):
                small_pos = (v, k, d)
    print("small k: distinct (k,d), zeros, negatives, minimum positive (value,k,d):",
          small_count, small_zero, small_neg, small_pos)

    degrees = Counter()
    root_hist = Counter()
    newton_nonnegative = 0
    bad_windows = 0
    seen = 0
    for m in layers:
        for r in range(-W, W+1):
            if m == 0 and r < 0:
                continue
            # For k>=K the active terms are fixed and have degree <=8 in k.
            # Reconstruct 8! times the polynomial in x=k-K by exact differences.
            vals = [coeff(k, m*k+r) for k in range(K, K+9)]
            diffs = []
            while vals:
                diffs.append(vals[0])
                vals = [b-a for a, b in zip(vals, vals[1:])]
            F = sum((factorial(8)//factorial(h)*c*fall[h] for h, c in enumerate(diffs)),
                    S.Poly(0, x, domain=S.ZZ))
            assert F.eval(10) == factorial(8)*coeff(K+10, m*(K+10)+r)
            seen += 1
            newton_nonnegative += all(c >= 0 for c in diffs)
            if F.is_zero:
                degrees["zero"] += 1
                continue
            degrees[int(F.degree())] += 1
            roots = F.intervals(inf=0, eps=S.Rational(1, 4)) if F.degree() else []
            root_hist[len(roots)] += 1
            # Check integers on both sides of each isolated root, including
            # possible integral roots; x=0 covers the first sign interval.
            probes = {0}
            for (lo, hi), mult in roots:
                probes.update(range(max(0, int(S.floor(lo))-1), int(S.ceiling(hi))+2))
            for z in sorted(probes):
                if F.eval(z) < 0:
                    if not bad_windows:
                        witness(K+z, m*(K+z)+r)
                    bad_windows += 1
                    break
    print("large k: first k, windows, degrees, distinct nonnegative roots per nonzero polynomial:",
          K, seen, dict(degrees), dict(root_hist))
    print("windows with nonnegative Newton coefficients:", newton_nonnegative,
          "windows containing a negative integer value:", bad_windows)
    mid = layers[len(layers)//2]
    print("central threshold example (k,m,r,d,coefficient):",
          (K, mid, 0, mid*K, coeff(K, mid*K)), flush=True)
```
