```python
from itertools import product, combinations
from math import comb, perm
from collections import Counter, defaultdict
from functools import lru_cache

import numpy as np
import sympy as sp

x = sp.Symbol("x")
pairs = [3 << (2*i) for i in range(4)]
forbidden = {pairs[i] | pairs[j] for i, j in combinations(range(4), 2)
             if (i, j) != (2, 3)}
bases = [b for b in range(256) if b.bit_count() == 4 and b not in forbidden]
assert len(bases) == 65
vrank = np.array([max((b & t).bit_count() for b in bases) for t in range(256)])
pop = np.array([t.bit_count() for t in range(256)])

@lru_cache(None)
def compute(L):
    n, r = sum(L), sum(L) - 4
    shape = tuple(l + 1 for l in L)
    coord = np.indices(shape)
    size = coord.sum(axis=0)
    full = sum((coord[i] == l).astype(int) << i for i, l in enumerate(L))
    rank = size - pop[full] + vrank[full]
    flat = np.ones(shape, dtype=bool)
    mult = np.ones(shape, dtype=np.int64)
    for i, l in enumerate(L):
        a = np.moveaxis(rank, i, 0)
        np.moveaxis(flat, i, 0)[:-1] &= a[1:] > a[:-1]
        mult *= np.array([comb(l, j) for j in range(l+1)])[coord[i]]
    layers = [flat & (rank == j) for j in range(r+1)]
    assert layers[0].sum() == layers[r].sum() == 1

    # Pack H exactly: Thm 4.9 bounds H(1) by 2^(r-1) times the
    # number of maximal chains, at most the number of ordered r-subsets.
    B = 1 << ((1 << (r-1)) * perm(n, r)).bit_length()
    f = np.zeros(shape, dtype=object)
    f.flat[0] = 1
    kernel = [(-1)**(d+1) * ((B**(d+1)-1)//(B-1)) for d in range(r+1)]
    top_sums = []
    for j in range(r):
        z = np.where(layers[j], f, 0)
        # Coordinatewise binomial transform sums F* over subflats.
        for i, l in enumerate(L):
            a = np.moveaxis(z, i, 0)
            for w in range(l, 0, -1):
                for v in range(w):
                    c = comb(w, v)
                    a[w] += a[v] if c == 1 else c * a[v]
        top_sums.append(int(z.flat[-1]))
        for k in range(j+1, r+1):
            m = layers[k]
            f[m] += kernel[k-j] * z[m]
    top_sums.append(int(f.flat[-1]))
    hB = sum((-B)**(r-j) * s for j, s in enumerate(top_sums))
    assert B*hB == sum((-1)**(r-j) * s for j, s in enumerate(top_sums))
    h = []
    for _ in range(r):
        hB, c = divmod(hB, B)
        h.append(c)
    assert hB == 0 and h == h[::-1] and sum(h) < B
    # Independent constant term from the spanning subsets, without flat filtering.
    mob = np.where(size % 2, -mult, mult)[rank == r].sum()
    assert h[0] == (-1)**r * int(mob) and h[0] > 0
    d = r-1
    g = []
    for i in range(d//2+1):
        g.append(h[i] - sum(g[j]*comb(d-2*j, i-j) for j in range(i)))
    assert all(c >= 0 for c in g)
    return tuple(h), tuple(g)

def polynomial(coeff):
    return sp.Poly.from_list(list(reversed(coeff)), x, domain=sp.ZZ)

def variations(s):
    s = [i for i in s if i]
    return sum(a != b for a, b in zip(s, s[1:]))

@lru_cache(None)
def certify(g):
    p = polynomial(g)
    q = p.sqf_part()
    chain = q.sturm()
    vm = variations([sp.sign(f.LC()) * (-1)**f.degree() for f in chain])
    vz = variations([sp.sign(f.eval(0)) for f in chain])
    return p.degree(), q.degree(), vm-vz, vm, vz

supports = [(0, 1, 2), (0, 4, 6)]
grid = {}
stats = Counter()
by_rank = defaultdict(set)
bad = []
for s, support in enumerate(supports):
    for lens in product(range(1, 5), repeat=3):
        L = [1]*8
        for i, l in zip(support, lens):
            L[i] = l
        h, g = compute(tuple(L))
        grid[s, lens] = h, g
        r = len(h)
        by_rank[r].add(g)
        deg, sqdeg, neg, vm, vz = certify(g)
        stats[r, deg, sqdeg, neg] += 1
        if neg != sqdeg:
            bad.append((s, lens, tuple(L), h, g, (deg, sqdeg, neg, vm, vz)))
        if lens in [(1, 1, 1), (4, 4, 4)]:
            print("example", s+1, lens, "H ascending", h, "gamma", g,
                  "Sturm variations (-inf,0)", (vm, vz), flush=True)

print("grid entries", len(grid), "distinct labeled lengths", compute.cache_info().currsize,
      "distinct polynomials", sum(map(len, by_rank.values())))
print("(rank, gamma degree, squarefree degree, distinct negative roots): entries",
      sorted(stats.items()))
print("counterexamples:", bad)

if not bad:
    # Seek the same exact separating points for every gamma polynomial at a rank.
    for r, gs in sorted(by_rank.items()):
        gs = sorted(gs)
        roots = [[ab for ab, m in polynomial(g).intervals(eps=sp.Rational(1, 10**8))]
                 for g in gs]
        separators = []
        for j in range(len(roots[0])-1):
            lo = max(a[j][1] for a in roots)
            hi = min(a[j+1][0] for a in roots)
            if lo >= hi:
                break
            for den in range(1, 100001):
                t = sp.Rational(sp.floor(lo*den)+1, den)
                if t < hi:
                    separators.append(t)
                    break
        d = len(roots[0])
        if len(separators) == d-1:
            for g in gs:
                p = polynomial(g)
                signs = [(-1)**d] + [sp.sign(p.eval(t)) for t in separators] + [1]
                assert variations(signs) == d and all(signs)
            print("rank", r, "distinct", len(gs), "common gamma separators", separators)
        else:
            print("rank", r, "distinct", len(gs), "no common separator certificate")

    @lru_cache(None)
    def interlace(long_h, short_h):
        p, q = polynomial(long_h), polynomial(short_h)
        common = sp.gcd(p, q)
        shared = common.degree()
        p, q = p.exquo(common).primitive()[1], q.exquo(common).primitive()[1]
        while q.degree() > 0:
            rem = (-p.prem(q)).primitive()[1]
            if rem.is_zero or rem.degree() != q.degree()-1 or rem.LC() <= 0:
                return "fail"
            p, q = q, rem
        return "weak" if shared else "strict"

    for s in range(2):
        edges = Counter()
        first_fail = None
        for lens in product(range(1, 5), repeat=3):
            for i in range(3):
                if lens[i] == 1:
                    continue
                prev = list(lens)
                prev[i] -= 1
                status = interlace(grid[s, lens][0], grid[s, tuple(prev)][0])
                edges[status] += 1
                if status == "fail" and first_fail is None:
                    first_fail = (lens, tuple(prev))
        print("shortening H* interlacing, grid", s+1, dict(edges), "first failure", first_fail)
```
