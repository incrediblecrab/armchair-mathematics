```python
from itertools import combinations_with_replacement, product
from collections import Counter, defaultdict
from math import comb, factorial
import numpy as np
import sympy as sp

pairs = (3, 12, 48, 192)
forbidden = {pairs[i] | pairs[j] for i in range(2) for j in range(i+1, 4)}
vr = np.array([min(4, s.bit_count()) - int(s in forbidden) for s in range(256)])
closure_extra = np.array([
    sum(1 << i for i in range(8)
        if not (s >> i & 1) and vr[s | (1 << i)] == vr[s])
    for s in range(256)
])
pop = np.array([s.bit_count() for s in range(256)])
bits = 1 << np.arange(8)

def canonical(L):
    a, b, c, d = (tuple(sorted(L[i:i+2])) for i in range(0, 8, 2))
    return sum(sorted((a, b)) + sorted((c, d)), ())

labeled = Counter(canonical(L) for L in product((1, 2, 3), repeat=8)
                  if 11 <= sum(L) <= 15)
pt = list(combinations_with_replacement((1, 2, 3), 2))
p2 = list(combinations_with_replacement(pt, 2))
reps = sorted((a+b+c+d for (a,b), (c,d) in product(p2, repeat=2)
               if 11 <= sum(a+b+c+d) <= 15), key=lambda L: (sum(L), L))
assert len(reps) == len(set(reps)) and set(reps) == set(labeled)

def compute(L):
    n, r = sum(L), sum(L)-4
    shape = tuple(v+1 for v in L)
    X = np.indices(shape, dtype=np.int16).reshape(8, -1)
    ell = np.array(L)[:, None]
    J = bits @ (X == ell)
    near = bits @ (X == ell-1)
    sizes = X.sum(axis=0)
    rank = sizes - pop[J] + vr[J]
    flat = (near & closure_extra[J]) == 0
    rows = [np.flatnonzero(flat & (rank == k)) for k in range(r+1)]
    assert len(rows[0]) == len(rows[-1]) == 1

    # Each saturated rank-k chain injects into a k-tuple of distinct labels.
    # By 4.9 its contribution to any F* coefficient is at most 2^r.
    # This bounds even the absolute partial sums in the signed recursion.
    assert (r+1)**2 * 2**r * factorial(n)//factorial(n-r) < 2**63
    F = np.zeros((rank.size, r+1), dtype=np.int64)
    F[0, 0] = 1
    H = np.zeros(r+1, dtype=np.int64)
    for k, ids in enumerate(rows):
        values = F[ids, :k+1]
        assert np.all(values >= 0) and np.array_equal(values, values[:, ::-1])
        T = np.zeros(shape+(k+1,), dtype=np.int64)
        T.reshape(-1, k+1)[ids] = values
        # Apply the binomial subflat transform along each series class.
        for axis, length in enumerate(L):
            B = T.swapaxes(0, axis)
            for t in range(1, length+1):
                B[t:] += B[t-1:-1]
        Z = T.reshape(-1, k+1)
        H[r-k:] += (-1)**(r-k) * Z[-1]
        for j in range(k+1, r+1):
            delta = j-k
            target = rows[j]
            term = (-1)**(delta+1) * Z[target]
            block = F[target, :j+1]
            for shift in range(delta+1):
                block[:, shift:shift+k+1] += term
            F[target, :j+1] = block

    h = tuple(map(int, H[:-1]))
    assert H[-1] == 0 and h == h[::-1]
    # Independent constant term: signed sum over all labeled spanning subsets.
    weights = np.ones(rank.size, dtype=np.int64)
    for i, length in enumerate(L):
        weights *= np.array([comb(length, j) for j in range(length+1)])[X[i]]
    mob = np.sum((weights * (1-2*(sizes % 2)))[rank == r])
    assert h[0] == (-1)**r * int(mob)
    rem, g = list(h), []
    for i in range((r-1)//2+1):
        a = rem[i]
        g.append(a)
        for t in range(r-2*i):
            rem[i+t] -= a*comb(r-1-2*i, t)
    assert not any(rem)
    return h, tuple(g)

z = sp.Symbol("z")
def variations(signs):
    a = [v for v in signs if v]
    return sum(v != w for v, w in zip(a, a[1:]))

def sturm(g):
    P = sp.Poly.from_list(list(g[::-1]), gens=z, domain=sp.QQ)
    S = P.exquo(P.gcd(P.diff()))
    seq = S.sturm()
    lead = [sp.sign(f.LC()) for f in seq]
    vm = variations([s*(-1)**f.degree() for s, f in zip(lead, seq)])
    v0 = variations([sp.sign(f.eval(0)) for f in seq])
    vp = variations(lead)
    return P.degree(), S.degree(), vm, v0, vp

def dyadic_sign(g, e):
    a, b = -(1 << max(e, 0)), 1 << max(-e, 0)
    v = sum(c*a**i*b**(len(g)-1-i) for i, c in enumerate(g))
    return (v > 0) - (v < 0)

results = defaultdict(list)
for L in reps:
    h, g = compute(L)
    cert = sturm(g)
    results[sum(L)-8].append((L, g, cert))
    d, ds, vm, v0, vp = cert
    if not (all(c > 0 for c in g) and vm-v0 == ds and vp == v0):
        print("INSPECT", L, "H ascending", h, "gamma", g, "Sturm", cert, flush=True)

for e, data in sorted(results.items()):
    gs = [g for _, g, _ in data]
    d = len(gs[0])-1
    exps = []
    for k in range(-24, 13):
        if len(exps) < d-1 and all(dyadic_sign(g, k) == (-1)**(len(exps)+1) for g in gs):
            exps.append(k)
    print("excess", e, "orbits", len(data), "labeled", sum(labeled[L] for L,_,_ in data),
          "distinct G", len(set(gs)), "g0 range", (min(g[0] for g in gs), max(g[0] for g in gs)),
          "(degG,degS,V-,V0,V+) counts", dict(Counter(c for _,_,c in data)),
          "common interior separators -2^k, k =", exps)
    if e == 7:
        by_multiset = defaultdict(list)
        for L,g,_ in data:
            by_multiset[tuple(sorted(L))].append((g,L))
        group = max(by_multiset.values(), key=lambda v: max(g[0] for g,L in v)-min(g[0] for g,L in v))
        for g,L in (min(group), max(group)):
            lengths = sorted(sum(L[i] for i in range(8) if q >> i & 1) for q in forbidden)
            print("same-multiset benchmark: L", L, "five circuit lengths", lengths, "gamma", g)
```
