```python
from itertools import combinations, permutations
from collections import Counter
from fractions import Fraction
from math import comb
import numpy as np
import sympy as sp

V = tuple(range(6))  # 5 denotes infinity
base = sorted({tuple(sorted(f)) for i in range(5) for f in
               [(5, i, (i+1) % 5), (i, (i+1) % 5, (i+3) % 5)]})
missing = sorted(set(combinations(V, 3)) - set(base))

def image(f, perm):
    return tuple(sorted(perm[v] for v in f))

group = [p for p in permutations(V) if {image(f, p) for f in base} == set(base)]
actions = [tuple(missing.index(image(f, p)) for f in missing) for p in group]
assert len(group) == 60 and len(base) == len(missing) == 10

# Omit the star at 5. Projection is injective on cycles over either field:
# a cycle supported on a tree is zero.
edges = list(combinations(range(5), 2))
def column(f):
    a, b, c = f
    boundary = {(b,c): 1, (a,c): -1, (a,b): 1}
    return tuple(boundary.get(e, 0) for e in edges)

det = sp.Matrix([column(f) for f in base]).det()
assert abs(det) == 2
print("base determinant:", det, "missing triangles in index order:", missing, flush=True)

def subset_ranks(faces, p):
    cols = [tuple(a % p for a in column(f)) for f in faces]
    n = len(cols)
    ranks = np.empty(1 << n, dtype=np.int16)
    basis = [None] * 10

    def visit(start, mask, rank):
        ranks[mask] = rank
        for i in range(start, n):
            v = list(cols[i])
            newmask = mask | (1 << i)
            for j in range(10):
                a = v[j]
                if not a:
                    continue
                row = basis[j]
                if row is None:
                    inv = pow(a, -1, p)
                    basis[j] = tuple((b * inv) % p for b in v)
                    visit(i+1, newmask, rank+1)
                    basis[j] = None
                    break
                for l in range(j, 10):
                    v[l] = (v[l] - a * row[l]) % p
            else:
                visit(i+1, newmask, rank)

    visit(0, 0, 0)
    return ranks

def chow(ranks, n):
    N = 1 << n
    masks = np.arange(N)
    r = int(ranks[-1])
    flat = np.ones(N, dtype=bool)
    for i in range(n):
        bit = 1 << i
        flat &= ((masks & bit) != 0) | (ranks[masks | bit] > ranks)
    levels = [np.flatnonzero(flat & (ranks == j)) for j in range(r+1)]
    assert levels[0].tolist() == [0] and levels[-1].tolist() == [N-1]

    # Solve W H* = Z(-x) on its top column, using Python integer coefficients.
    H = np.zeros((N, r+1), dtype=object)
    for j, src in enumerate(levels):
        H[src, r-j] = (-1)**(r-j)
    for q in range(r, 0, -1):
        L = r-q+1
        sums = np.zeros((N, L), dtype=object)
        sums[levels[q]] = H[levels[q], :L]
        for i in range(n):
            pair = sums.reshape(-1, 2, 1 << i, L)
            pair[:, 0] += pair[:, 1]
        for j in range(q):
            src = levels[j]
            d = q-j
            contribution = sums[src] if d % 2 else -sums[src]
            h = H[src]
            for k in range(d+1):
                h[:, k:k+L] += contribution
            H[src] = h

    h = list(map(int, H[0]))
    assert h.pop() == 0 and h == h[::-1]
    # Independent constant-term check using the subset expansion of chi_M.
    mu = sum((-1)**int(s).bit_count() for s in np.flatnonzero(ranks == r))
    assert h[0] == (-1)**r * mu > 0
    return h, len(np.flatnonzero(flat))

def gamma(h):
    rem = h.copy()
    d = len(h)-1
    g = []
    for i in range(d//2+1):
        c = rem[i]
        g.append(c)
        for j in range(d-2*i+1):
            rem[i+j] -= c * comb(d-2*i, j)
    assert not any(rem)
    return tuple(g)

t = sp.symbols("t")
def sturm(c):
    P = sp.Poly.from_list(list(reversed(c)), t, domain=sp.QQ)
    F = P.sqf_part()
    assert F.eval(0) != 0
    seq = F.sturm()
    def variations(vals):
        signs = [1 if a > 0 else -1 for a in vals if a != 0]
        return sum(a != b for a,b in zip(signs, signs[1:]))
    vminus = variations([Q.LC() * (-1)**Q.degree() for Q in seq])
    vzero = variations([Q.eval(0) for Q in seq])
    return int(F.degree()), vminus, vzero

gammas = []
summary = Counter()
deltas = Counter()
for k, expected in [(2,2), (3,5), (4,7)]:
    seen = set()
    orbit_count = 0
    for A in combinations(range(10), k):
        if A in seen:
            continue
        orb = {tuple(sorted(action[i] for i in A)) for action in actions}
        assert not (seen & orb)
        seen |= orb
        orbit_count += 1
        faces = base + [missing[i] for i in A]
        results = []
        tables = []
        for p in (2, 251):
            R = subset_ranks(faces, p)
            tables.append(R)
            assert R[1023] == (9 if p == 2 else 10)
            assert all(R[1023 ^ (1 << i)] == 9 for i in range(10))
            h, nf = chow(R, len(faces))
            g = gamma(h)
            sg, sh = sturm(g), sturm(h)
            gammas.append(g)
            results.append(g)
            summary[(p, int(R[-1]), sg, sh)] += 1
            print("added", A, "orbit", len(orb), "p", p, "rank", int(R[-1]),
                  "flats", nf, "G ascending", g,
                  "Sturm (sqf degree,V(-inf),V(0)) G,H:", sg, sh, flush=True)
            if sh[1] - sh[2] != sh[0]:
                print("COUNTEREXAMPLE faces", faces, "p", p, "H ascending", h, flush=True)
        changed = np.flatnonzero(tables[0] != tables[1])
        profile = Counter((int(s).bit_count(), int(tables[0][s]), int(tables[1][s]))
                          for s in changed)
        delta = tuple(b-a for a,b in zip(*results))
        deltas[(tuple(sorted(profile.items())), delta)] += 1
    assert orbit_count == expected and len(seen) == comb(10,k)

print("case counts by (p,rank,G Sturm,H Sturm):", dict(summary))
print("case counts by (changed-subset profile (size,r2,rQ), G_Q-G_2):", dict(deltas))

# Seek a single sign certificate for all quartics, in addition to the Sturm counts.
if all(len(g) == 5 and g[-1] > 0 and g[0] > 0 for g in gammas):
    def scaled_eval(g, u):
        a,b = u.numerator,u.denominator
        return sum(c*a**i*b**(4-i) for i,c in enumerate(g))
    grid = sorted({Fraction(-a, 2**j) for a in range(1,33) for j in range(15)})
    cuts = []
    for u in grid:
        sign = (-1)**(len(cuts)+1)
        vals = [sign*scaled_eval(g,u) for g in gammas]
        if min(vals) > 0:
            cuts.append((str(u), sign, min(vals)))
            if len(cuts) == 3:
                break
    print("common cuts (t, sign, minimum signed denominator^4 G(t)):", cuts)
```
