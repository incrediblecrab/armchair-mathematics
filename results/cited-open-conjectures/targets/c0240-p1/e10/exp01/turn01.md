```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from sympy import nextprime

# First exhaust the one- and two-run profiles at every rank. Use 189 only
# as a determinant bound, never as a cutoff for a positive-free-rank model.
def dot(x, y):
    return sum(a*b for a, b in zip(x, y))

def sub(x, y):
    return tuple(a-b for a, b in zip(x, y))

def canonical_sign(x):
    return x if next(a for a in x if a) > 0 else tuple(-a for a in x)

def det(x, y):
    return x[0]*y[1] - x[1]*y[0]

def bezout(a, b):
    if b == 0:
        return (1 if a > 0 else -1), 0
    x, y = bezout(b, a % b)
    return y, x - (a//b)*y

def models(lengths):
    k = len(lengths)
    points = [(j,) if k == 1 else (j, i)
              for i, size in enumerate(lengths) for j in range(size)]
    W = {sub(sub(x, y), z) for x in points for y in points for z in points}
    rows = sorted({canonical_sign(sub(x, y)) for x, y in combinations(W, 2)})
    cutoff = (max(x[0] for x in rows) if k == 1 else
              max(abs(det(x, y)) for x, y in combinations(rows, 2)))
    assert cutoff <= 3**k * (10-k)

    def valid(n, v):
        D = tuple(dot(x, v) % n for x in points)
        if len(set(D)) != 10 or n//gcd(n, v[0]) < 4:
            return None
        if sum((x+v[0]) % n in D for x in D) != 10-k:
            return None
        return D

    # No W equality. Mixed radix is injective on all the necessary labels.
    radix = 1 + max(abs(x[0]) for x in rows)
    v = (1,) if k == 1 else (1, radix)
    n = int(nextprime(max(abs(dot(x, v)) for x in rows)))
    assert not any(dot(x, v) % n == 0 for x in rows)
    D = valid(n, v)
    if D is not None:
        yield 0, 1, n, v, D, ()

    if k == 2:
        lines = defaultdict(set)
        for a, b in rows:
            m = gcd(a, b)
            lines[a//m, b//m].add(m)
        for u, scalars in lines.items():
            orders = {e for m in scalars for e in range(1, m+1) if m % e == 0}
            # The actual row-generated lattice is <h*u>, not <u>.
            indices = {gcd(*(m for m in scalars if m % e == 0)) for e in orders}
            for h in sorted(indices):
                b0, b1 = bezout(*u)
                assert u[0]*b0 + u[1]*b1 == 1
                free = (-u[1], u[0])
                p = int(nextprime(max(h, max(abs(dot(x, free)) for x in rows))))
                n = h*p
                v = tuple((p*b + h*f) % n for b, f in zip((b0, b1), free))
                killed = tuple(i for i, x in enumerate(rows) if dot(x, v) % n == 0)
                expected = tuple(i for i, x in enumerate(rows)
                                 if det(x, u) == 0 and gcd(*x) % h == 0)
                assert killed == expected
                D = valid(n, v)
                if D is not None:
                    yield 1, h, n, v, D, killed

    seen = set()
    for n in range(10, cutoff+1):
        for s in range(1, n):
            # Unit multiplication can normalize a step to gcd(step,n).
            if n % s or n//s < 4:
                continue
            for v in ([(s,)] if k == 1 else ((s, a) for a in range(n))):
                if gcd(n, *v) != 1:
                    continue
                D = valid(n, v)
                if D is None:
                    continue
                killed = tuple(i for i, x in enumerate(rows) if dot(x, v) % n == 0)
                if not killed or killed in seen:
                    continue
                if k == 2 and not any(det(rows[killed[0]], rows[j]) for j in killed[1:]):
                    continue
                seen.add(killed)
                yield k, n, n, v, D, killed

def diff_signature(n, D):
    ids = {}
    return tuple(ids.setdefault((x-y) % n, len(ids)) for x in D for y in D)

def local_bound(n, D):
    # Count distinct nonempty holes in the union of an anchor's blocks
    # having at least as many placements as the anchor. Add the empty hole once.
    diffs = sorted({(x-y) % n for x in D for y in D})
    ix = {x:i for i, x in enumerate(diffs)}
    point_masks = [sum(1 << ix[(x-y) % n] for y in D) for x in D]
    P = [0]*1024
    for h in range(1, 1024):
        b = h & -h
        q = point_masks[b.bit_length()-1]
        P[h] = q if h == b else q & P[h-b]
    freq = Counter(P[1:])
    assert sum(freq.values()) == 1023 and all(m & (1 << ix[0]) for m in freq)
    masks = [(m, m.bit_count(), w) for m, w in freq.items()]
    anchors = set()
    for m, k, _ in masks:
        if k >= 2:
            A = tuple(x for x in diffs if m & (1 << ix[x]))
            anchors.add(min(tuple(sorted((x-t) % n for x in A)) for t in A))
    peak = 0
    live = 0
    for A in anchors:
        k = len(A)
        eligible = [(m, w) for m, size, w in masks if size >= k]
        score = 1
        for j, t in enumerate(A):
            earlier = sum(1 << ix[(a-t) % n] for a in A[:j])
            score += sum(w for m, w in eligible if not (m & earlier))
        peak = max(peak, score)
        live += score >= 1025
    return peak, live

for lengths in [(10,)] + [(10-i, i) for i in range(1, 6)]:
    counts, live, max_n, max_U = Counter(), Counter(), Counter(), Counter()
    cache, examples, torsion = {}, [], Counter()
    for rank, h, n, v, D, eq in models(lengths):
        counts[rank] += 1
        max_n[rank] = max(max_n[rank], n)
        if 0 < rank < len(lengths):
            torsion[h] += 1
        key = diff_signature(n, D)
        if key not in cache:
            cache[key] = local_bound(n, D)
        peak, remaining = cache[key]
        max_U[rank] = max(max_U[rank], peak)
        if remaining:
            live[rank] += 1
            examples.append((rank, n, v, peak, remaining))
    print("lengths", lengths, "W-strata by rank", dict(counts),
          "rank-one torsion", dict(sorted(torsion.items())),
          "largest representative n", dict(max_n),
          "max exact anchor bound", dict(max_U),
          "strata still needing a certificate", dict(live),
          "distinct difference profiles", len(cache))
    print("hardest representatives (rank,n,parameters,U,live anchor orbits):",
          sorted(examples, key=lambda x: -x[3])[:5], flush=True)
```
