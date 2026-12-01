```python
from itertools import combinations, permutations
from collections import Counter
from fractions import Fraction
from math import comb
import numpy as np
import sympy as sp

vertices = tuple(range(1, 7))
base = tuple(tuple(map(int, s)) for s in
             "123 124 135 146 156 236 245 256 345 346".split())
missing = sorted(set(combinations(vertices, 3)) - set(base))
edges = {e: i for i, e in enumerate(combinations(vertices, 2))}
z = sp.Symbol("z")

actions = []
for perm in permutations(vertices):
    def image(t):
        return tuple(sorted(perm[i-1] for i in t))
    if {image(t) for t in base} == set(base):
        actions.append(tuple(missing.index(image(t)) for t in missing))

def orbit(D):
    return {tuple(sorted(a[i] for i in D)) for a in actions}

def label(D):
    return ",".join("".join(map(str, missing[i])) for i in D)

def ranks(triangles, p):
    cols = []
    for i, j, k in triangles:
        v = [0] * len(edges)
        v[edges[j,k]], v[edges[i,k]], v[edges[i,j]] = 1, p-1, 1
        cols.append(tuple(v))
    rk = np.empty(1 << len(cols), dtype=np.int8)
    basis = [None] * len(edges)

    def visit(start, mask, r):
        rk[mask] = r
        for j in range(start, len(cols)):
            v = cols[j]
            for i in range(len(edges)):
                c = v[i]
                if not c:
                    continue
                b = basis[i]
                if b is None:
                    inv = pow(c, -1, p)
                    basis[i] = tuple(inv*x % p for x in v)
                    visit(j+1, mask | (1 << j), r+1)
                    basis[i] = None
                    break
                v = tuple((x-c*y) % p for x, y in zip(v, b))
            else:
                visit(j+1, mask | (1 << j), r)
    visit(0, 0, 0)
    return rk

def gamma(triangles, p):
    rk = ranks(triangles, p)
    n, N, r = len(triangles), len(rk), int(rk[-1])
    assert int(rk[(1 << len(base))-1]) == {2: 9, 3: 10}[p]
    flat = np.ones(N, dtype=bool)
    for i in range(n):
        k = 1 << i
        a = rk.reshape(-1, 2*k)
        flat.reshape(-1, 2*k)[:, :k] &= a[:, :k] < a[:, k:]
    ids = [np.flatnonzero(flat & (rk == j)) for j in range(r+1)]
    assert list(ids[0]) == [0] and list(ids[r]) == [N-1]

    # F[j] stores the full F*_{0,T} for each rank-j flat T.
    # Object arrays keep all polynomial arithmetic in Python integers.
    F = [np.zeros((len(ids[j]), j+1), dtype=object) for j in range(r+1)]
    F[0][0, 0] = 1
    for j in range(r):
        Z = np.zeros((N, j+1), dtype=object)
        Z[ids[j]] = F[j]
        for i in range(n):
            k = 1 << i
            a = Z.reshape(-1, 2*k, j+1)
            a[:, k:] += a[:, :k]
        # Z[T] now sums F* over exactly the rank-j subflats of T.
        for t in range(j+1, r+1):
            d = t-j
            A = Z[ids[t]]
            if d % 2 == 0:
                A = -A
            for s in range(d+1):
                F[t][:, s:s+j+1] += A

    H = [0] * (r+1)
    xH = [0] * (r+1)
    for j in range(r+1):
        d = r-j
        for s, c in enumerate(F[j].sum(axis=0)):
            v = (-1)**d * int(c)
            H[s+d] += v
            xH[s] += v
    assert H[r] == 0 and H[:r] == H[:r][::-1] and xH == [0] + H[:r]
    # Independent constant-term check: signed sum over spanning subsets.
    mu = sum((-1)**int(m).bit_count() for m in np.flatnonzero(rk == r))
    assert H[0] == (-1)**r * mu and H[0] > 0

    rem, g = H[:r], []
    for k in range((r-1)//2+1):
        c = rem[k]
        g.append(c)
        for s in range(r-2*k):
            rem[k+s] -= c * comb(r-1-2*k, s)
    assert not any(rem)
    while g[-1] == 0:
        g.pop()
    return r, int(flat.sum()), tuple(g)

def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)), z, domain=sp.QQ)
    Q = P.sqf_part()
    chain = Q.sturm()
    def variations(vals):
        signs = [sp.sign(v) for v in vals if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    v = (variations([f.LC()*(-1)**f.degree() for f in chain]),
         variations([f.eval(0) for f in chain]),
         variations([f.LC() for f in chain]))
    assert Q.eval(0) != 0
    return Q.degree(), v[0]-v[1], v

example = tuple(sorted(missing.index(tuple(map(int, s)))
                       for s in "134 234 125 126".split()))
print("group order", len(actions), "specified example representative", label(min(orbit(example))))
print("Each field entry: (rank, flat count, ascending gamma, (sqf degree, negative count, variations at -inf/0/+inf))")
polys, diffs, failures = set(), Counter(), []
for k in range(2, 6):
    seen = set()
    sizes = []
    for D in combinations(range(len(missing)), k):
        if D in seen:
            continue
        O = orbit(D)
        assert D == min(O) and not O.intersection(seen)
        seen.update(O)
        sizes.append(len(O))
        results = []
        for p in (2, 3):
            r, nf, g = gamma(base + tuple(missing[i] for i in D), p)
            cert = sturm(g)
            results.append((r, nf, g, cert))
            polys.add(g)
            if cert[0] != cert[1]:
                failures.append((label(D), p, g, cert))
        g2, g3 = [a[2] for a in results]
        if len(g2) == len(g3):
            diffs[tuple(b-a for a, b in zip(g2, g3))] += 1
        print(label(D), "orbit", len(O), "F2", results[0], "F3", results[1], flush=True)
    assert len(seen) == comb(10, k)
    print("size", k, "orbits", len(sizes), "labelled choices", sum(sizes))
print("distinct G", len(polys), "G3-G2 frequencies by orbit", dict(diffs), "deficits", failures)

# Look for a compact independently checkable common sign certificate.
def scaled(g, t):
    a, b, d = t.numerator, t.denominator, len(g)-1
    return sum(c*a**i*b**(d-i) for i, c in enumerate(g))

if not failures and all(len(g) == 5 for g in polys):
    for bound in (2, 4, 8, 16, 32, 64, 128, 256):
        points = sorted({Fraction(-a, b) for a in range(1, min(bound, 8)+1)
                         for b in range(1, bound+1)})
        separators = []
        for t in points:
            sign = (-1, 1, -1)[len(separators)]
            vals = [scaled(g, t) for g in polys]
            if min(sign*v for v in vals) > 0:
                separators.append((str(t), min(vals), max(vals)))
                if len(separators) == 3:
                    break
        if len(separators) == 3:
            print("common separators (z, min b^4 G, max b^4 G)", separators,
                  "min leading", min(g[-1] for g in polys),
                  "min constant", min(g[0] for g in polys))
            break
```
