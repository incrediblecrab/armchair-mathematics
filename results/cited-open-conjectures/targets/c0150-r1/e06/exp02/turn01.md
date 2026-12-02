```python
from functools import cache
from itertools import combinations
from math import comb

p = 998244353
points = (3, 243)

# A rooted tree is the sorted tuple of its child trees; () is a leaf.
def hub(*children):
    return tuple(sorted(children))

@cache
def order(t):
    return 1 + sum(map(order, t))

def forests(m, types, first=0):
    if m == 0:
        yield ()
        return
    for i in range(first, len(types)):
        t = types[i]
        if order(t) <= m:
            for tail in forests(m - order(t), types, i):
                yield (t,) + tail

types = []
for k in range(1, 6):
    new = [hub(*f) for f in forests(k - 1, types)]
    types.extend(new)
assert [sum(order(t) == k for t in types) for k in range(1, 6)] == [1, 1, 2, 4, 9]

leaf = ()
end3 = hub(hub(leaf))
mid3 = hub(leaf, leaf)
center4 = hub(leaf, leaf, leaf)
leaf4 = hub(mid3)
P, Q = (end3, center4), (mid3, leaf4)

def evaluator(q):
    inv = [0] + [pow((1 - pow(q, j, p)) % p, -1, p) for j in range(1, 35)]

    @cache
    def rooted(t):
        b = [0, 1]
        for u in t:
            bu, su = rooted(u)
            factor = [su] + [-x for x in bu[1:]]
            out = [0] * (len(b) + len(bu) - 1)
            for i, x in enumerate(b):
                for j, y in enumerate(factor):
                    out[i + j] += x * y
            b = [x % p for x in out]
        return tuple(b), sum(x * inv[j] for j, x in enumerate(b)) % p

    return lambda t: rooted(t)[1]

S = [evaluator(q) for q in points]

def half(c, bundle):
    return hub(*c, *bundle)

def join(a, b):
    return hub(*a, b)

def det(v, w):
    return (v[0] * w[1] - v[1] * w[0]) % p

def ratio_ties(rows):
    buckets, zeros = {}, []
    for i, (a, b) in enumerate(rows):
        if (a, b) == (0, 0):
            zeros.append(i)
        else:
            key = a * pow(b, -1, p) % p if b else "infinity"
            buckets.setdefault(key, []).append(i)
    pairs = {ij for bucket in buckets.values() for ij in combinations(bucket, 2)}
    pairs.update((min(i, j), max(i, j)) for i in zeros for j in range(len(rows)) if i != j)
    return pairs

print("m n contexts pairs zero_KQ@(3,243) ties@(3,243) ties_both product_squared_det@(3,243)")
total = 0
for m in range(3, 10):
    contexts = sorted(hub(*f) for f in forests(m, types))
    assert len(set(contexts)) == len(contexts)
    halves = [(half(c, P), half(c, Q)) for c in contexts]
    values = [[(s(a), s(b)) for a, b in halves] for s in S]
    tied = [ratio_ties(v) for v in values]
    products = [1, 1]
    for i, j in combinations(range(len(contexts)), 2):
        for h in range(2):
            d = det(values[h][i], values[h][j])
            assert (d == 0) == ((i, j) in tied[h])
            products[h] = products[h] * (d * d % p) % p
    common = sorted(tied[0] & tied[1])
    count = comb(len(contexts), 2)
    total += count
    print(m, 2*m+16, len(contexts), count,
          [sum(b == 0 for a, b in v) for v in values],
          list(map(len, tied)), len(common), products)
    for i, j in common:
        print("SURVIVOR: m,C,E =", m, contexts[i], contexts[j])

    # Independently evaluate both whole trees, not just the two half-products.
    c, e = (hub(leaf, leaf, leaf), hub(end3)) if m == 3 else (contexts[0], contexts[-1])
    cp, cq, ep, eq = half(c, P), half(c, Q), half(e, P), half(e, Q)
    sample = []
    for s in S:
        a, b = s(join(cp, eq)), s(join(cq, ep))
        assert (a - b) % p == det((s(cp), s(cq)), (s(ep), s(eq)))
        sample.append((a, b))
    if m == 3:
        print("n=22 sample: C carries three leaves, E carries one end-rooted P3;",
              "(S_before,S_after) at each point:", sample)
print("total distinct-context comparisons:", total)
```
