```python
from functools import cache
from fractions import Fraction
from itertools import accumulate, combinations, permutations
from math import comb, factorial, lcm, prod

def simplex(dim, budget):
    if not dim:
        yield ()
        return
    for t in range(budget + 1):
        for v in simplex(dim - 1, budget - t):
            yield (t,) + v

def indices(u, r):
    I = tuple(accumulate((1 + g for g in u[1:r]), initial=0))
    J = tuple(accumulate((1 + g for g in u[r:]), initial=u[0]))
    return I, J

def vand(X):
    return prod(y - x for x, y in combinations(X, 2))

def run(r, k):
    d, cap, dim = comb(r, 2) + k, 2*k, 2*r - 1
    grid = list(simplex(dim, cap))
    outside = (cap + 1,) + (1,)*(dim - 1)
    Io, Jo = indices(outside, r)
    nmax, Smax = Io[-1] + Jo[-1], sum(Io) + sum(Jo)
    # A permutation product has at most Smax linear factors. The sum of
    # its coefficients at shape degree d is at most C(Smax,d)*nmax**d.
    # This radix permits signed decoding even after the permutation sum.
    w = (2*factorial(r)*comb(Smax, d)*nmax**d).bit_length()
    B = 1 << w
    half, mask = B//2, B - 1
    entry = []
    for n in range(nmax + 1):
        row = [1] + [0]*d
        for h in range(1, n):
            f = h*B + n-h
            for j in range(min(h, d), 0, -1):
                row[j] += f*row[j-1]
        entry.append(row[:1 + min(d, max(0, n-1))])

    @cache
    def prefix(ns):
        if not ns:
            return (1,) + (0,)*d
        a, b = prefix(ns[:-1]), entry[ns[-1]]
        return tuple(sum(b[j]*a[m-j] for j in range(min(m+1, len(b))))
                     for m in range(d+1))

    @cache
    def term(ns):
        a = prefix(ns[:-1])
        return sum(v*a[d-j] for j, v in enumerate(entry[ns[-1]]))

    perms = [(perm, (-1)**sum(x > y for x, y in combinations(perm, 2)))
             for perm in permutations(range(r))]

    def direct(I, J):
        z = sum(sign*term(tuple(sorted(i + J[j] for i, j in zip(I, perm))))
                for perm, sign in perms)
        coeff = []
        for _ in range(d+1):
            v = ((z + half) & mask) - half
            coeff.append(v)
            z = (z-v) >> w
        assert z == 0 and coeff == coeff[::-1]
        return tuple(coeff[:d//2+1])

    raw, den = {}, {}
    for u in grid:
        s, a, b = u[0], u[1:r], u[r:]
        if a > b:
            v = (s,) + b + a
            raw[u], den[u] = raw[v], den[v]
        else:
            I, J = indices(u, r)
            raw[u], den[u] = direct(I, J), vand(I)*vand(J)

    L = lcm(*set(den.values()))
    C = {u: tuple(f*(L//den[u]) for f in raw[u]) for u in grid}
    for j in range(dim):
        for u in grid:
            if u[j]:
                continue
            line = [u[:j] + (t,) + u[j+1:] for t in range(cap - sum(u) + 1)]
            for step in range(1, len(line)):
                for t in range(len(line)-1, step-1, -1):
                    C[line[t]] = tuple(x-y for x, y in zip(C[line[t]], C[line[t-1]]))

    # Highest index degree comes exclusively from powers of (a+b).
    for u in grid:
        if sum(u) == cap:
            assert all(c == comb(d, p)*C[u][0] for p, c in enumerate(C[u]))

    # Reconstruct a mixed gap pattern outside the interpolation simplex.
    rec = [0]*(d//2+1)
    for u, row in C.items():
        wt = prod(comb(n, h) for n, h in zip(outside, u))
        if wt:
            for p, c in enumerate(row):
                rec[p] += wt*c
    fo = direct(Io, Jo)
    assert all(v*vand(Io)*vand(Jo) == L*f for v, f in zip(rec, fo))

    neg = sum(c < 0 for row in C.values() for c in row)
    zero = sum(c == 0 for row in C.values() for c in row)
    total = len(grid)*(d//2+1)
    least = min((c, u, p) for u, row in C.items() for p, c in enumerate(row) if c > 0)
    mismatch = sum((c == 0) != (f == 0) for u in grid for c, f in zip(C[u], raw[u]))
    fmin, uf, pf = min((f, u, p) for u in grid for p, f in enumerate(raw[u]))
    print("r,k,d:", (r,k,d), "simplex:", len(grid), "Newton (-,0,+):",
          (neg, zero, total-neg-zero), flush=True)
    print("least positive:", str(Fraction(least[0], L)), "alpha,p:", least[1:])
    print("Newton/direct zero-status mismatches:", mismatch, "minimum direct F:",
          fmin, "I,J,p:", *indices(uf,r), pf)
    print("off-simplex check I,J,p,F:", Io, Jo, d//2, fo[-1], flush=True)
    if neg:
        for p in range(d//2+1):
            bad = [u for u in grid if C[u][p] < 0]
            if bad:
                u = min(bad, key=lambda a: (sum(a), a))
                print("negative difference:", u, p, str(Fraction(C[u][p], L)),
                      "I,J,F:", *indices(u,r), raw[u][p], flush=True)
    prefix.cache_clear()
    term.cache_clear()

# The first three cases cross the threshold d > 2R-(r-1), where the
# consecutive minor at shift zero can no longer contribute at all.
for r, k in [(4,4), (4,5), (4,6), (5,3), (5,4)]:
    run(r, k)
```
