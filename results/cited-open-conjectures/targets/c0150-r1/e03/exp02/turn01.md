```python
from collections import defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement
from math import comb

P = 998244353

def forests(weights, total, start=0):
    if total == 0:
        yield ()
        return
    for i in range(start, len(weights)):
        if weights[i] > total:
            break
        for tail in forests(weights, total - weights[i], i):
            yield (i,) + tail

trees, orders = [], []
for n in range(1, 6):
    new = [tuple(trees[i] for i in f) for f in forests(orders, n - 1)]
    trees.extend(new)
    orders.extend([n] * len(new))
assert [orders.count(n) for n in range(1, 6)] == [1, 1, 2, 4, 9]
limbs, weights = trees[1:], orders[1:]

def parents(t):
    par = []
    def visit(children, parent):
        v = len(par)
        par.append(parent)
        for child in children:
            visit(child, v)
    visit(t, -1)
    return par

def one_source_signature(t):
    par = parents(t)
    n = len(par)
    h = [1] * n
    for v in range(n - 1, 0, -1):
        h[par[v]] += h[v]
    # Base n+1 digits encode the exact multiplicities of all hook sizes.
    unit = [(n + 1)**j for j in range(n + 1)]
    sig = [sum(unit[s] for s in h)]
    for v in range(1, n):
        s = h[v]
        sig.append(sig[par[v]] - unit[s] + unit[n - s])
    return tuple(sorted(sig))

def multiply(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i + j] += x * y
    return tuple(z % P for z in c)

def evaluator(q, bins, n):
    inv = [0] + [pow(1 - pow(q, j, P), -1, P) for j in range(1, n + 1)]

    @cache
    def message(t):
        # Return F_T(z) = S_T - B_T(z); B_T(z) = z * product F_child(z).
        a = (1,)
        for child in t:
            a = multiply(a, message(child))
        s = sum(x * inv[j + 1] for j, x in enumerate(a)) % P
        return (s,) + tuple(-x % P for x in a)

    assert message(((),))[0] == (inv[1]**2 - inv[2]) % P
    factors = [message(b) for b in bins]

    @cache
    def kernel(i, j):
        a = multiply(factors[i], factors[j])
        return tuple(sum(x * inv[r + d + 1] for r, x in enumerate(a)) % P
                     for d in range(len(factors[0])))

    def value(triple):
        i, j, k = triple
        return sum(x * y for x, y in zip(kernel(i, j), factors[k])) % P

    for t in [(0, 0, 0), (0, len(bins)//2, len(bins)-1)]:
        assert value(t) == message(tuple(bins[i] for i in t))[0]
    return value

total = 0
for m, expected in [(7, 19), (8, 36), (9, 59)]:
    n = 3*m + 4
    bin_ids = list(forests(weights, m))
    bins = [tuple(limbs[i] for i in b) for b in bin_ids]
    assert len(bins) == expected
    inventories = defaultdict(list)
    for t in combinations_with_replacement(range(len(bins)), 3):
        inv = tuple(sorted(i for b in t for i in bin_ids[b]))
        inventories[inv].append(t)
    count = sum(map(len, inventories.values()))
    total += count
    blocks = [(inv, g) for inv, g in inventories.items() if len(g) > 1]
    pair_count = sum(comb(len(g), 2) for _, g in blocks)
    print("m,n,bins,triples,inventories,multi-inventories,triples-in-multi,pairs:",
          m, n, len(bins), count, len(inventories), len(blocks),
          sum(len(g) for _, g in blocks), pair_count)

    def shape(t):
        return tuple(bins[b] for b in t)

    for inv, g in blocks:
        first = one_source_signature(shape(g[0]))
        assert all(one_source_signature(shape(t)) == first for t in g[1:])
    print("Pairs with identical exact one-source hook signatures:", pair_count)

    for q in (3, 243):
        if not blocks:
            break
        value = evaluator(q, bins, n)
        remaining = []
        product = 1
        for inv, g in blocks:
            buckets = defaultdict(list)
            vals = []
            for t in g:
                v = value(t)
                vals.append(v)
                buckets[v].append(t)
            for x, y in combinations(vals, 2):
                product = product * (x - y)**2 % P
            remaining.extend((inv, ts) for ts in buckets.values() if len(ts) > 1)
        if m == 7 and q == 3:
            inv, g = min(blocks, key=lambda a: (max(weights[i] for i in a[0]),
                                                 len(set(a[0])), a[0]))
            print("Example: limb ID -> parents (root has parent -1):",
                  {i: parents(limbs[i]) for i in sorted(set(inv))})
            print("Example bin triples and full residues:",
                  [(tuple(bin_ids[b] for b in t), value(t)) for t in g[:2]])
        blocks = remaining
        print("q,product-of-squared-differences,surviving-inventories,surviving-pairs:",
              q, product, len({inv for inv, _ in blocks}),
              sum(comb(len(ts), 2) for _, ts in blocks))
    for inv, ts in blocks:
        print("SURVIVORS (canonical child tuples, leaf = ()):", [shape(t) for t in ts])
assert total == 45756
```
