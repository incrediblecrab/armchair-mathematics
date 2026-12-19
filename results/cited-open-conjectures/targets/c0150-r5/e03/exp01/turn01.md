```python
from collections import defaultdict
from functools import cache
from itertools import combinations
from math import prod
import numpy as np

B = 24
P, Q = 998244353, 3
R, T = 1000000007, 2

def partitions(n, least=1):
    if n == 0:
        yield ()
    for k in range(least, n + 1):
        for tail in partitions(n - k, k):
            yield (k,) + tail

arms = [a for s in range(2, B + 1) for a in partitions(s) if len(a) >= 2]
count = [1] + [0] * B
for k in range(1, B + 1):
    for s in range(k, B + 1):
        count[s] += count[s - k]
assert len(arms) == len(set(arms)) == sum(count[1:]) - B

def spider_evaluator(q, p):
    inv = [0] + [pow((1 - pow(q, j, p)) % p, -1, p) for j in range(1, 2*B + 3)]
    def L(f):
        return sum(c * inv[j] for j, c in enumerate(f)) % p

    # H[k] excludes the parent's color from the first vertex of a k-vertex path.
    H = [[1]]
    for k in range(1, B + 2):
        f = [0] + H[-1]
        H.append([L(f)] + [(-c) % p for c in f[1:]])

    @cache
    def conditional(a):
        if not a:
            return (0, 1)
        f, h = conditional(a[:-1]), H[a[-1]]
        g = [0] * (len(f) + len(h) - 1)
        for i, c in enumerate(f):
            for j, d in enumerate(h):
                g[i+j] += c*d
        return tuple(v % p for v in g)

    @cache
    def value(a):
        v = L(conditional(a))
        if len(a) == 2:
            assert v == H[sum(a) + 1][0]  # Same path rooted at an endpoint.
        return v
    return value

first, second = spider_evaluator(Q, P), spider_evaluator(T, R)
v = np.array([first(a) for a in arms], dtype=np.int64)
primes = [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89]
# Prime factorization encodes multiset union exactly; a pair's code is <= 2**48.
u = np.array([prod(primes[k-1] for k in a) for a in arms], dtype=np.int64)
assert len(set(map(int, u))) == len(arms) and int(u.max()) <= 2**B

groups = defaultdict(list)
for i, a in enumerate(arms):
    groups[sum(a), len(a)].append(i)
groups = {g: np.array(ids, dtype=np.int32) for g, ids in groups.items()}
batches = defaultdict(list)
keys = sorted(groups)
for i, g in enumerate(keys):
    for h in keys[i:]:
        batches[g[0]+h[0]+2, g[1]+h[1]].append((g, h))

# Columns: splits, unions, comparisons within unions, first ties, second ties.
stats = defaultdict(lambda: [0]*5)
examples, survivors = [], []
max_splits = 0
for (n, num_arms), batch in sorted(batches.items()):
    left, right = [], []
    for g, h in batch:
        x, y = groups[g], groups[h]
        if g == h:
            a, b = np.triu_indices(len(x))
            left.append(x[a])
            right.append(x[b])
        else:
            left.append(np.repeat(x, len(y)))
            right.append(np.tile(y, len(x)))
    i, j = np.concatenate(left), np.concatenate(right)
    union, residue = u[i]*u[j], (v[i]*v[j]) % P
    perm = np.lexsort((residue, union))
    union, residue = union[perm], residue[perm]
    sizes = np.diff(np.r_[0, np.flatnonzero(union[1:] != union[:-1])+1, len(i)])
    row = stats[n]
    row[0] += len(i)
    row[1] += len(sizes)
    row[2] += int(sizes @ (sizes-1)) // 2
    max_splits = max(max_splits, int(sizes.max()))

    tied = (union[1:] == union[:-1]) & (residue[1:] == residue[:-1])
    starts = np.flatnonzero(tied & ~np.r_[False, tied[:-1]]) if tied.size else ()
    for start in starts:
        end = int(start) + 1
        while end < len(tied) and tied[end]:
            end += 1
        bucket = perm[start:end+1]
        for x, y in combinations(bucket, 2):
            A, B1, C, D = (arms[k] for k in (i[x], j[x], i[y], j[y]))
            assert sorted(A+B1) == sorted(C+D) and {A, B1} != {C, D}
            r1, r2 = second(A)*second(B1) % R, second(C)*second(D) % R
            record = (n, A, B1, C, D, int(residue[start]), r1, r2)
            row[3] += 1
            if len(examples) < 5:
                examples.append(record)
            if r1 == r2:
                row[4] += 1
                survivors.append(record)

totals = list(map(sum, zip(*stats.values())))
assert totals[0] == len(arms)*(len(arms)+1)//2
print("half-spiders:", len(arms), "orders:", (min(stats), max(stats)))
print("splits, unions, within-union comparisons, first ties, second ties:", totals)
print("maximum splits for one union:", max_splits)
print("order 50:", stats[50])
print("orders with first ties:", [(n, row[3]) for n, row in sorted(stats.items()) if row[3]])
print("sample first ties (n,A,B,C,D,common first residue,second residues):", examples)
print("all survivors:", survivors)
```
