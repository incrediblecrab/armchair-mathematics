```python
from itertools import combinations, permutations
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb
import networkx as nx
import numpy as np
import sympy as sp

edges = list(combinations(range(7), 2))
bit = {e: 1 << i for i, e in enumerate(edges)}
N = 1 << len(edges)

def bits(m):
    while m:
        b = m & -m
        yield b
        m ^= b

def edge_list(m):
    return [edges[b.bit_length() - 1] for b in bits(m)]

reps = sorted((sum(bit[tuple(sorted(e))] for e in G.edges())
               for G in nx.graph_atlas_g() if len(G) == 7),
              key=lambda g: (g.bit_count(), g))
assert len(reps) == 1044

pb = np.array([[bit[tuple(sorted((p[u], p[v])))] for u, v in edges]
               for p in permutations(range(7))], dtype=np.int32).T.copy()
def images(m):
    a = np.zeros(5040, dtype=np.int32)
    for b in bits(m):
        a += pb[b.bit_length() - 1]
    return a

typ = np.full(N, -1, dtype=np.int16)
for i, g in enumerate(reps):
    orbit = images(g)
    assert np.all(typ[orbit] == -1)
    typ[orbit] = i
assert np.all(typ >= 0)
weights = np.bincount(typ)

bounds = [(sum(bit[e] for e in combinations(U, 2)), 2*k - 3)
          for k in range(2, 8) for U in combinations(range(7), k)]
def sparse(m):
    return all((m & u).bit_count() <= c for u, c in bounds)

rank, tight_cl = [], []
for g in reps:
    r = (g.bit_count() if sparse(g)
         else max(rank[typ[g ^ b]] for b in bits(g)))
    rank.append(r)
    basis = 0
    for b in bits(g):
        if sparse(basis | b):
            basis |= b
    assert basis.bit_count() == r
    cl = basis
    for u, c in bounds:
        if (basis & u).bit_count() == c:
            cl |= u
    assert cl & g == g
    tight_cl.append(cl)

rk = np.array(rank, dtype=np.int8)[typ]
closure = np.arange(N, dtype=np.int32)
for b in bits(N - 1):
    rr = rk.reshape(-1, 2, b)
    closure.reshape(-1, 2, b)[:, 0, :] |= (
        (rr[:, 0, :] == rr[:, 1, :]).astype(np.int32) * b)
for g, cl in zip(reps, tight_cl):
    assert np.array_equal(closure[images(g)], images(cl))

x = sp.Symbol("x")
def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

@cache
def sturm(h):
    if len(h) == 1:
        return 0, 0, 0, (0, 0, 0)
    f = sp.Poly.from_list(list(reversed(h)), gens=x, domain=sp.QQ)
    s = f.sqf_part()
    chain = s.sturm()
    vm = variations([(-1)**p.degree() * p.LC() for p in chain])
    vz = variations([p.eval(0) for p in chain])
    vp = variations([p.LC() for p in chain])
    assert s.eval(0) != 0
    return s.degree(), vm-vz, vz-vp, (vm, vz, vp)

aug, flags, H, gamma, flat_profiles = [], [], [], [], []
census, labeled, outcomes = Counter(), Counter(), Counter()
failures = []
for i, g in enumerate(reps):
    r = rank[i]
    sub = np.array([0], dtype=np.int32)
    for b in bits(g):
        sub = np.concatenate((sub, sub | b))
    flats = sub[(closure[sub] & g) == sub]
    hist = np.bincount(typ[flats], minlength=len(reps))
    assert hist[i] == 1
    flat_profiles.append(tuple(map(int, np.bincount(rk[flats], minlength=r+1))))

    # D[d] sums the bottom-row entries of B^{-1} over proper flats of corank d.
    D = [[0] * (r-d+1) for d in range(r+1)]
    f = np.zeros(1 << max(0, r-1), dtype=object)
    f[0] = 1
    for j in np.flatnonzero(hist):
        if j == i:
            continue
        k, n = rank[j], int(hist[j])
        assert j < i and k < r
        for a, v in enumerate(aug[j]):
            D[r-k][a] += n*v
        if k:
            # Flags whose greatest internal flat has rank k.
            f[1 << (k-1):1 << k] += n * flags[j]
    flags.append(f)

    A, corr = [int(r == 0)] + [0]*r, [0]*(r+1)
    for d in range(1, r+1):
        for a, v in enumerate(D[d]):
            v *= (-1)**d
            for b in range(d+1):
                A[a+b] -= v
            corr[a+d] += v
    aug.append(A)
    h = [v+w for v, w in zip(A, corr)]
    if r:
        assert h.pop() == 0
    h = tuple(h)
    assert h == h[::-1] and min(h) > 0
    H.append(h)

    # Independent flag-h computation, Theorem 4.9.
    beta = f.copy()
    for k in range(r-1):
        z = beta.reshape(-1, 2, 1 << k)
        z[:, 1, :] -= z[:, 0, :]
    n = max(0, r-1)
    ga = [0]*(n//2+1)
    for s in range(1 << max(0, r-2)):
        if not (s & (s << 1)):
            ga[s.bit_count()] += int(beta[(len(f)-1) ^ s])
    rebuilt = [0]*(n+1)
    for a, v in enumerate(ga):
        for b in range(n-2*a+1):
            rebuilt[a+b] += v * comb(n-2*a, b)
    assert tuple(rebuilt) == h
    gamma.append(tuple(ga))

    sd, neg, pos, vs = sturm(h)
    census[r] += 1
    labeled[r] += int(weights[i])
    outcomes[(r, len(h)-1, sd, neg, pos)] += 1
    if neg != sd:
        failures.append((edge_list(g), h, tuple(ga), sd, neg, pos, vs))

assert sum(census.values()) == 1044 and sum(labeled.values()) == N
print("rank / graph types / labeled restrictions:",
      [(r, census[r], labeled[r]) for r in sorted(census)])
print("(rank, H degree, squarefree degree, negative roots, positive roots): counts",
      sorted(outcomes.items()))
print("distinct H:", len(set(H)), "failures:", len(failures))
for m in [sum(bit[e] for e in combinations(range(4), 2)), N-1]:
    i = int(typ[m])
    print("control:", edge_list(m), "rank", rank[i], "flats by rank", flat_profiles[i],
          "H ascending", H[i], "gamma ascending", gamma[i], "Sturm", sturm(H[i]))
for row in failures[:5]:
    print("WITNESS (edges, H, gamma, squarefree degree, negative, positive, variations):", row)

# Seek a compact common sign certificate for the entire rank-11 stratum.
def homogeneous(g, t):
    p, q = t.numerator, t.denominator
    v, power = g[-1], 1
    for c in reversed(g[:-1]):
        power *= q
        v = p*v + c*power
    return v

quintics = sorted({g for g, r in zip(gamma, rank) if r == 11})
if all(len(g) == 6 and g[-1] > 0 and g[0] > 0 for g in quintics):
    runs = [[-1, []]]
    for t in sorted({Fraction(-a, b) for a in range(1, 25) for b in range(1, 151)}):
        v = homogeneous(quintics[0], t)
        sign = (v > 0) - (v < 0)
        if sign and all(sign*homogeneous(g, t) > 0 for g in quintics[1:]):
            if sign != runs[-1][0]:
                runs.append([sign, []])
            runs[-1][1].append(t)
    if runs[-1][0] != 1:
        runs.append([1, []])
    if len(runs) == 6:
        cuts = [min(ts, key=lambda t: (abs(t.numerator)+t.denominator, t.denominator))
                for _, ts in runs[1:-1]]
        print("rank-11 common cuts:", list(map(str, cuts)),
              "signs from -infinity through cuts to 0:", [s for s, _ in runs],
              "minimum absolute denominator-cleared evaluations:",
              [min(abs(homogeneous(g, t)) for g in quintics) for t in cuts])
    else:
        print("rank-11 distinct quintics:", len(quintics),
              "common sign runs detected:", [s for s, _ in runs])
```
