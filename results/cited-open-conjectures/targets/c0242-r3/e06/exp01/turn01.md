```python
from itertools import accumulate, count, islice, product
from math import comb, gcd, isqrt, prod
from collections import Counter

def prime(m):
    return m >= 2 and all(m % d for d in range(2, isqrt(m) + 1))

ns = list(islice((n for n in count(9001, 2)
                  if not any(prime(m) for m in range(n - 2, n + 2))), 16))

def distances(x):
    return tuple(prod(abs(a - b) for b in x if b != a) for a in x)

def moments(n, x):
    w = [(-1)**k * comb(n, k) for k in x]
    return tuple(sum(a * k**j for a, k in zip(w, x)) for j in range(len(x)))

control = moments(15, (5, 6, 9, 10))
assert control == (0, 0, 0, 60060)
print("control moments:", control)

# Parameterizations can coincide. Count both parameter hits and distinct supports.
shapes = {}
for g in product((1, 3, 5, 7, 9), repeat=4):
    if g == g[::-1]:
        continue
    base = tuple(accumulate(g, initial=0))
    D = distances(base)
    D = tuple(v // gcd(*D) for v in D)
    for h in range(1, 96, 2):
        x = tuple(h * v for v in base)
        if x not in shapes:
            shapes[x] = [D, 0]
        assert shapes[x][0] == D
        shapes[x][1] += 1

print("dimensions:", ns)
print("distinct gap vectors and parameter tuples per n:",
      len(shapes), sum(m for _, m in shapes.values()))

prefix = Counter()
raw = Counter()
ties = Counter()
pair_gaps = Counter()
placements = 0
examples = {}
for n in ns:
    B = [1]
    for k in range(n):
        B.append(B[-1] * (n - k) // (k + 1))
    row = Counter()
    for x, (D, mult) in shapes.items():
        end = n - x[4]
        placements += max(0, end + 1)
        a = x[1]
        lo, hi = 0, end + 1
        while lo < hi:
            k = (lo + hi) // 2
            if B[k + a] * D[1] > B[k] * D[0]:
                lo = k + 1
            else:
                hi = k
        if lo > end or B[lo + a] * D[1] != B[lo] * D[0]:
            continue
        layers = tuple(lo + v for v in x)
        P = tuple(B[k] * d for k, d in zip(layers, D))
        length = next((i for i in range(2, 5) if P[i] != P[0]), 5)
        for j in range(2, length + 1):
            row[j] += 1
            prefix[j] += 1
            raw[j] += mult
        matched = tuple(i for i in range(5) if P[i] == P[0])
        ties[matched] += 1
        pair_gaps[a] += 1
        examples.setdefault(matched, (n, layers))
        if length == 5:
            M = moments(n, layers)
            assert M[:4] == (0, 0, 0, 0)
            assert M[4] == (-1)**lo * B[lo] * distances(layers)[0]
            rows = tuple(2 * sum((-1)**k * comb(n-3, k-t) for k in layers
                                 if 0 <= k-t <= n-3) for t in range(4))
            assert rows == (0, 0, 0, 0)
            print("COUNTEREXAMPLE:", n, layers, "moments:", M, "resiliency rows:", rows)
    print(n, "distinct first 2,3,4,5 equal:", *(row[j] for j in range(2, 6)))

print("distinct translated supports covered:", placements)
print("total distinct first 2,3,4,5 equal:", *(prefix[j] for j in range(2, 6)))
print("with parameter multiplicity:", *(raw[j] for j in range(2, 6)))
print("exact sets of indices matching P0 among first-pair hits:", dict(ties))
print("first-pair hits by physical first gap:", dict(sorted(pair_gaps.items())))
print("first witness per match pattern:", examples)
```
