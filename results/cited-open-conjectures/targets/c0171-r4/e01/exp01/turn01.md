```python
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, factorial, isqrt

import networkx as nx
import numpy as np
import sympy as sp

S = 10**12
# F[p]/S <= 1/sqrt(p) < (F[p]+1)/S. Index 0 is never used for an edge.
F = np.array([0] + [isqrt(S*S // p) for p in range(1, 82)], dtype=np.int64)

@lru_cache(None)
def tables(k):
    masks = np.arange(1 << k, dtype=np.int64)
    bits = (masks[:, None] >> np.arange(k)) & 1
    return masks, bits, bits.sum(axis=1)

def profile(a):
    d = [v.bit_count() for v in a]
    return tuple((d[i], tuple(sorted(d[j] for j in range(len(a)) if a[i] >> j & 1)))
                 for i in range(len(a)))

def allowed(s, t):
    return [sum(1 << j for j, v in enumerate(t) if v == u) for u in s]

def extend(a, b, opts, perm, used):
    """Find an adjacency-preserving bijection extending the supplied prefix."""
    i = len(perm)
    if i == len(a):
        return tuple(perm)
    want = sum(1 << v for j, v in enumerate(perm) if a[i] >> j & 1)
    avail = opts[i] & ~used
    while avail:
        bit = avail & -avail
        avail ^= bit
        v = bit.bit_length() - 1
        if b[v] & used == want:
            perm.append(v)
            ans = extend(a, b, opts, perm, used | bit)
            perm.pop()
            if ans is not None:
                return ans
    return None

def subset_orbits(a):
    # For each point stabilizer, find one automorphism for each possible
    # image of the next vertex. Together these generate the full group.
    k = len(a)
    masks, bits, _ = tables(k)
    s = profile(a)
    opts = allowed(s, s)
    generators = []
    order = 1
    for i in range(k):
        fixed = (1 << i) - 1
        images = 1
        for j in range(i+1, k):
            if s[i] != s[j] or (a[i] ^ a[j]) & fixed:
                continue
            p = extend(a, a, opts, list(range(i)) + [j], fixed | (1 << j))
            if p is not None:
                images += 1
                generators.append(bits @ np.array([1 << v for v in p]))
        order *= images
    rep = masks.copy()
    while generators:
        old = rep.copy()
        for g in generators:
            rep = np.minimum(rep, rep[g])
        if np.array_equal(rep, old):
            break
    sizes = np.bincount(rep, minlength=1 << k)
    return np.flatnonzero(sizes), sizes, order

def adjoin(a, mask):
    k = len(a)
    return tuple(v | (((mask >> i) & 1) << k) for i, v in enumerate(a)) + (mask,)

def order_eight(seven):
    # Every graph can be obtained by deleting and reinserting a minimum-degree
    # vertex. Profiles only select buckets; deduplication uses exact isomorphism.
    buckets = defaultdict(list)
    result = []
    for a in seven:
        reps, _, _ = subset_orbits(a)
        for mask in map(int, reps):
            b = adjoin(a, mask)
            if mask.bit_count() > min(v.bit_count() for v in b[:-1]):
                continue
            s = profile(b)
            bucket = buckets[tuple(sorted(s))]
            if any(extend(b, c, allowed(s, t), [], 0) is not None for c, t in bucket):
                continue
            bucket.append((b, s))
            result.append(b)
    assert len(result) == 12346
    return result

bases = defaultdict(list)
for g in nx.graph_atlas_g():
    if 2 <= len(g) <= 7:
        bases[len(g)].append(tuple(sum(1 << j for j in g[i]) for i in range(len(g))))
bases[8] = order_eight(bases[7])

connected = {1: 1}
for h in range(2, 10):
    connected[h] = (1 << comb(h, 2)) - sum(
        comb(h-1, j-1) * connected[j] * (1 << comb(h-j, 2)) for j in range(1, h)
    )

def exact(a, mask, e):
    h = len(a) + 1
    b = adjoin(a, mask)
    edges = [(i, j) for j in range(h) for i in range(j) if b[j] >> i & 1]
    d = [v.bit_count() for v in b]
    d[-1] += 1
    products = Counter(d[i]*d[j] for i, j in edges)
    products.update([2*d[-1], 2])
    gap = sum(c/sp.sqrt(p) for p, c in products.items()) - sp.Rational(e+3, 2)
    return sp.expand(gap), edges

print("Interval denominator:", S, flush=True)
for h in range(3, 10):
    k = h-1
    masks, bits, pop = tables(k)
    full = (1 << k) - 1
    width = comb(h, 2) + 2
    low = 10**18
    near = []
    rooted = labeled = 0

    # Delete the distinguished root, not an arbitrary vertex: its remaining
    # graph may be disconnected. Neighbor subsets modulo its automorphisms
    # enumerate exactly the rooted isomorphism classes.
    for a in bases[k]:
        reps, sizes, aut = subset_orbits(a)
        deg = np.array([v.bit_count() for v in a])
        edges = [(i, j) for j in range(k) for i in range(j) if a[j] >> i & 1]
        z = reps[(reps != 0) & (len(edges) + pop[reps] >= h)]
        if not len(z):
            continue
        closed = np.array(a) | (1 << np.arange(k))
        step = np.bitwise_or.reduce(np.where(bits, closed, 0), axis=1)
        reach = z.copy()
        ecc = np.ones_like(z)
        for _ in range(k-1):
            nxt = step[reach]
            if np.array_equal(nxt, reach):
                break
            ecc += nxt != reach
            reach = nxt
        ok = reach == full
        z, ecc = z[ok], ecc[ok]
        if not len(z):
            continue
        rooted += len(z)
        labeled += (factorial(k) // aut) * int(sizes[z].sum())

        incident = bits[z]
        d = deg + incident
        rd = 1 + pop[z]
        lower = F[2*rd] + F[2] - (ecc+3)*(S//2)
        for i, j in edges:
            lower += F[d[:, i]*d[:, j]]
        for i in range(k):
            lower += incident[:, i]*F[rd*d[:, i]]

        newlow = int(lower.min())
        if newlow < low:
            low = newlow
            near = [r for r in near if r[0] <= low + width]
        for j in np.flatnonzero(lower <= low + width):
            near.append((int(lower[j]), a, int(z[j]), int(ecc[j])))

    # Independent coverage check with a fixed root label: count all connected
    # labeled graphs and subtract the labeled trees.
    assert labeled == connected[h] - h**(h-2), (h, labeled)
    best = None
    ties = 0
    for _, a, mask, e in near:
        val, edges = exact(a, mask, e)
        sign = -1 if best is None else sp.sign(sp.expand(val-best))
        assert sign in (-1, 0, 1)
        if sign == -1:
            best, ties, witness = val, 1, (e, edges)
        elif sign == 0:
            ties += 1
    print(f"h={h} rooted_classes={rooted} fixed_root_labeled={labeled} "
          f"min_interval=[{low},{low+width}]/{S} exact={best} "
          f"minimizing_classes={ties} root={k} (ecc,cap_edges)={witness}", flush=True)
```
