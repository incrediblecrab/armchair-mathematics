```python
from collections import Counter
from functools import lru_cache
from itertools import accumulate, combinations_with_replacement, permutations
from math import factorial, prod

import numpy as np
import sympy as sp

x = sp.Symbol("x")

@lru_cache(None)
def sturm_certificate(h):
    p = sp.Poly.from_list(h[::-1], x, domain=sp.ZZ).sqf_part()
    degree = int(p.degree())
    zero = int(p.eval(0) == 0)
    if zero:
        p = p.exquo(sp.Poly(x, x, domain=sp.ZZ))
    chain = [p]
    a, b = p, p.diff()
    while not b.is_zero:
        chain.append(b)
        # A positive pseudo-divisor makes prem a positive multiple
        # of the ordinary rational remainder.
        rem = -a.prem(b if b.LC() > 0 else -b)
        a, b = b, rem.primitive()[1] if not rem.is_zero else rem

    def variations(values):
        signs = [v > 0 for v in values if v != 0]
        return sum(u != v for u, v in zip(signs, signs[1:]))

    left = variations(int(f.LC()) * (-1)**int(f.degree()) for f in chain)
    right = variations(int(f.eval(0)) for f in chain)
    return degree, left, right, zero

def search(a, b):
    # Sort rows to quotient the first shore; act on row masks to
    # quotient the second shore. No interchange of shores is used.
    perms = [
        [sum(((v >> j) & 1) << pi[j] for j in range(b))
         for v in range(1 << b)]
        for pi in permutations(range(b))
    ]
    orbit, reps, sizes = {}, [], []
    for rows in combinations_with_replacement(range(1 << b), a):
        if rows in orbit:
            continue
        i = len(reps)
        images = {tuple(sorted(p[v] for v in rows)) for p in perms}
        orbit.update(dict.fromkeys(images, i))
        reps.append(rows)
        sizes.append(len(images) * factorial(a) //
                     prod(factorial(k) for k in Counter(rows).values()))
    assert sum(sizes) == 1 << (a * b)

    levels = [[] for _ in range(a*b + 1)]
    ranks, children, edge_counts = [], [], []
    for i, rows in enumerate(reps):
        edges = [(u, v) for u, row in enumerate(rows)
                 for v in range(b) if row & (1 << v)]
        e = len(edges)
        levels[e].append(i)
        edge_counts.append(e)
        parent = list(range(a+b))
        def find(v):
            while parent[v] != v:
                v = parent[v]
            return v
        cc = a+b
        child = Counter()
        for u, v in edges:
            s, t = find(u), find(a+v)
            if s != t:
                parent[s] = t
                cc -= 1
            r = list(rows)
            r[u] ^= 1 << v
            child[orbit[tuple(sorted(r))]] += 1
        ranks.append(e-a-b+cc)
        children.append(child)
    del orbit

    # A bridge deletion preserves nullity; a nonbridge deletion lowers it.
    good = [i for level in levels for i in level
            if all(ranks[u] == ranks[i]-1 for u in children[i])]
    index = {i: j for j, i in enumerate(good)}
    ge = np.array([edge_counts[i] for i in good], dtype=np.int64)
    h = [None] * len(good)
    previous = {}
    tested = repeated = zeros = 0
    rank_hist = Counter()

    for e, level in enumerate(levels):
        n = int(np.searchsorted(ge, e))
        den = e-ge[:n]
        current = {}
        for i in level:
            # N(T,S) counts actual subgraphs in orbit S inside a fixed T.
            # Sum over single-edge deletions, then divide by |T|-|S|:
            # each occurrence of S survived that many deletions.
            counts = np.zeros(len(good), dtype=np.int64)
            for u, m in children[i].items():
                counts[:n] += m * previous[u][:n]
            assert not np.any(counts[:n] % den)
            counts[:n] //= den
            current[i] = counts
            if i not in index:
                continue
            j, r = index[i], ranks[i]
            if not r:
                assert e == 0
                poly = (1,)
            else:
                # Take first differences to multiply h(S) by 1+x+...+x^d.
                diff = [0] * (r+2)
                diff[r], diff[r+1] = (-1)**r, -(-1)**r
                for k in np.flatnonzero(counts[:n]):
                    k = int(k)
                    d = r-ranks[good[k]]
                    assert d > 0
                    m = (-1)**(d+1) * int(counts[k])
                    for l, c in enumerate(h[k]):
                        z = m*c
                        diff[l] += z
                        diff[l+d+1] -= z
                coeff = list(accumulate(diff))
                assert coeff[-2:] == [0, 0]
                poly = tuple(coeff[:-2])
                assert poly == poly[::-1] and poly[-1] > 0
            h[j] = poly
            counts[j] = 1
            degree, left, right, zero = sturm_certificate(poly)
            if left-right+zero != degree:
                edges = [(u, v) for u, row in enumerate(reps[i])
                         for v in range(b) if row & (1 << v)]
                print("DEFICIT", (a,b), "edges (left,right)", edges,
                      "rank", r, "H ascending", poly, "sqf,V-,V0,z",
                      (degree,left,right,zero), flush=True)
                return False
            tested += 1
            repeated += int(degree != len(poly)-1)
            zeros += zero
            rank_hist[r] += 1
        previous = current

    full, = levels[-1]
    assert np.array_equal(previous[full], [sizes[i] for i in good])
    assert tested == len(good)
    print("HOST", (a,b), "all orbits", len(reps),
          "bridgeless tested (orbits,labeled)", (tested,sum(sizes[i] for i in good)),
          "deficits", 0, "orbits with repeated roots", repeated,
          "orbits with zero root", zeros, flush=True)
    print("orbit counts by nullity", sorted(rank_hist.items()))
    full_h = h[index[full]]
    print("full H ascending", full_h, "sqf,V-,V0,z",
          sturm_certificate(full_h), flush=True)
    return True

for host in [(4,4), (4,5), (5,5)]:
    if not search(*host):
        break
```
