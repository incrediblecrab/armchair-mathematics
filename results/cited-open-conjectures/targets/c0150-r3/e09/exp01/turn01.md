```python
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from math import comb
import numpy as np

children, sizes = [], []
for n in range(1, 6):
    old = range(len(children))
    new = [t for r in range(n) for t in combinations_with_replacement(old, r)
           if sum(sizes[i] for i in t) == n - 1]
    children.extend(new)
    sizes.extend([n] * len(new))
assert [sizes.count(i) for i in range(1, 6)] == [1, 1, 2, 4, 9]

N = comb(21, 5)
def rank(t):
    return sum(comb(x+j, j+1) for j, x in enumerate(t))

def evaluations(q, p):
    den = [(1 - pow(q, j, p)) % p for j in range(1, 53)]
    inv = [0] + [pow(x, -1, p) for x in den]
    D = 1
    for x in den:
        D = D*x % p

    def L(f):
        return sum(x*inv[j] for j, x in enumerate(f)) % p

    def mul(f, g):
        out = [0] * (len(f) + len(g) - 1)
        for i, x in enumerate(f):
            for j, y in enumerate(g):
                out[i+j] += x*y
        return [v % p for v in out]

    avoid = []
    for kids in children:
        f = [0, 1]
        for i in kids:
            f = mul(f, avoid[i])
        avoid.append([L(f)] + [(-x) % p for x in f[1:]])

    out = np.full(N, p, dtype=np.uint32)
    def visit(t, f):
        if len(t) == 5:
            out[rank(t)] = L(f)
            return
        for i in range(t[-1] if t else 0, 17):
            visit(t + (i,), mul(f, avoid[i]))
    visit((), [0, 1])
    assert np.all(out < p)
    assert int(out[0]) == sum((-1)**j * comb(5, j) * inv[j+1] *
                              pow(inv[1], 5-j, p) for j in range(6)) % p
    return out, D

pa, pb = 998244353, 167772161
A, Da = evaluations(3, pa)
B, Db = evaluations(7, pb)
print("limbs (ID = index, entries = child IDs):", children)
print("one-sided multisets:", N, "D_52(a), D_52(b):", Da, Db, flush=True)

def edges(P, Q):
    es = [(0, 1)]
    def attach(parent, i):
        v = len(es) + 1
        es.append((parent, v))
        for child in children[i]:
            attach(v, child)
    for center, half in enumerate((P, Q)):
        for i in half:
            attach(center, i)
    return es

positions = range(10)
masks = [(s, tuple(i for i in positions if i not in s))
         for s in combinations(positions, 5)]
weights = np.array([[comb(i+j, j+1) for i in range(17)] for j in range(5)],
                   dtype=np.uint16)

def scan(k):
    supports = np.array(list(combinations(range(17), k)), dtype=np.intp)
    ng = len(supports)
    w = weights[:, supports.T]
    @lru_cache(None)
    def half_a(t):
        idx = (w[0,t[0]] + w[1,t[1]] + w[2,t[2]] +
               w[3,t[3]] + w[4,t[4]])
        return A[idx]

    groups = trees = pairs = ties = doubles = 0
    cert = 1
    for cuts in combinations(range(1, 10), k-1):
        bounds = (0,) + cuts + (10,)
        seq = tuple(i for i in range(k)
                    for _ in range(bounds[i+1] - bounds[i]))
        splits = set()
        for u, v in masks:
            h, g = tuple(seq[i] for i in u), tuple(seq[i] for i in v)
            if h <= g:
                splits.add((h, g))
        splits = sorted(splits)
        m = len(splits)
        groups += ng
        trees += ng*m
        pairs += ng*comb(m, 2)
        if m < 2:
            continue

        # Each column is one actual ten-limb multiset; never compare columns.
        vals = np.empty((m, ng), dtype=np.uint32)
        for j, (h, g) in enumerate(splits):
            vals[j] = np.multiply(half_a(h), half_a(g), dtype=np.uint64) % pa
        ordered = vals.T.copy()
        ordered.sort(axis=1)
        hit_rows = np.flatnonzero(np.any(ordered[:, 1:] == ordered[:, :-1], axis=1))
        for r in hit_rows:
            labels = supports[r].tolist()
            seen = {}
            for j, (h, g) in enumerate(splits):
                key = int(vals[j, r])
                P, Q = tuple(labels[i] for i in h), tuple(labels[i] for i in g)
                b = int(B[rank(P)]) * int(B[rank(Q)]) % pb
                bucket = seen.setdefault(key, [])
                for P0, Q0, b0 in bucket:
                    ties += 1
                    cert = cert * pow(b-b0, 2, pb) % pb
                    if b == b0:
                        doubles += 1
                        print("DOUBLE TIE:", (P0,Q0), (P,Q),
                              "edges:", edges(P0,Q0), edges(P,Q), flush=True)
                bucket.append((P, Q, b))
    half_a.cache_clear()
    return groups, trees, pairs, ties, doubles, cert

total = [0]*5
cert = 1
print("distinct limb types | groups, splits, within-group pairs, ties at a, double ties, squared-difference product at b")
for k in range(1, 11):
    row = scan(k)
    total = [x+y for x, y in zip(total, row[:5])]
    cert = cert * row[5] % pb
    print(k, row, flush=True)
assert total[0] == comb(26, 10) and total[1] == comb(N+1, 2)
print("TOTAL:", *total, "product:", cert)
```
