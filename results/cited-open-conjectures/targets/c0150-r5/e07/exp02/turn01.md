```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement
from math import comb

P = 998244353

def partitions(n, top):
    if n == 0:
        yield ()
    for a in range(min(n, top), 0, -1):
        for rest in partitions(n - a, a):
            yield (a,) + rest

def multiply(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return [v % P for v in out]

def evaluator(s, parts, q):
    n = 3*s + 4
    moment = [0] + [pow((1 - pow(q, j, P)) % P, -1, P)
                    for j in range(1, n + 1)]

    # Return H_T = S_T - F_T, where F_T(z) = z * product(H_child(z)).
    def exclusion(children):
        prod = [1]
        for h in children:
            prod = multiply(prod, h)
        total = sum(v * moment[j] for j, v in enumerate(prod, 1)) % P
        return [total] + [-v % P for v in prod]

    path = [None, exclusion(())]
    for k in range(2, s + 1):
        path.append(exclusion((path[-1],)))
    H = [exclusion(path[a] for a in part) for part in parts]

    @cache
    def contracted(i, j):
        ab = multiply(H[i], H[j])
        return tuple(sum(x * moment[1 + k + d] for d, x in enumerate(ab)) % P
                     for k in range(s + 2))

    def residue(i, j, k):
        return sum(x*y for x, y in zip(contracted(i, j), H[k])) % P

    for i, j, k in [(0, 0, 0), (0, len(parts)//2, len(parts)-1)]:
        abc = multiply(multiply(H[i], H[j]), H[k])
        assert residue(i, j, k) == sum(x * moment[d] for d, x in enumerate(abc, 1)) % P
    return residue

def stats(keys):
    counts = Counter(keys)
    return dict(classes=len(counts), nonsingleton_classes=sum(v > 1 for v in counts.values()),
                trees_with_partner=sum(v for v in counts.values() if v > 1),
                unordered_pairs=sum(comb(v, 2) for v in counts.values()), largest=max(counts.values()))

for s in range(9, 13):
    parts = list(partitions(s, s))
    r3, r9 = (evaluator(s, parts, q) for q in (3, 9))
    # Base 64 encodes arm multiplicities without carries: there are at most 36 arms.
    arm = [sum(64**(a-1) for a in part) for part in parts]
    rows = []
    for i, j, k in combinations_with_replacement(range(len(parts)), 3):
        pool = arm[i] + arm[j] + arm[k]
        degrees = tuple(sorted((len(parts[i]), len(parts[j]), len(parts[k]))))
        rows.append((pool, degrees, r3(i,j,k), r9(i,j,k), (i,j,k)))
    assert len(rows) == comb(len(parts)+2, 3)
    print("s, n, partitions, trees:", s, 3*s+4, len(parts), len(rows))
    print("  same pool:", stats(row[0] for row in rows))
    print("  same pool and degree sequence:", stats(row[:2] for row in rows))
    print("  q=3 tied pairs, within pool / within pool+degree / whole order:",
          stats((r[0],r[2]) for r in rows)["unordered_pairs"],
          stats(r[:3] for r in rows)["unordered_pairs"],
          stats(r[2] for r in rows)["unordered_pairs"])
    ties = defaultdict(list)
    for _, _, a, b, triple in rows:
        ties[a,b].append(triple)
    survivors = [v for v in ties.values() if len(v) > 1]
    print("  distinct residue pairs across whole order:", len(ties),
          "surviving tree pairs:", sum(comb(len(v),2) for v in survivors))
    for group in survivors:
        print("  SURVIVORS:", [tuple(parts[i] for i in t) for t in group])
```
