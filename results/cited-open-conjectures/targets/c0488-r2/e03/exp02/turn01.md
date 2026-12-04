```python
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import gcd

N = 42
indices = range(5)
quints = list(combinations_with_replacement(indices, 5))
quartics = [tuple(q.count(i) for i in indices)
            for q in combinations_with_replacement(indices, 4)]
omega = sorted((p for p in product(range(5), repeat=5)
                if sum(p) == 4 and 4 not in p[1:4]), reverse=True)
print("omega'_17, H'_17:", omega[16],
      sum(x * 4**(3-i) for i, x in enumerate(omega[16][:4])))

def canonical(A, j):
    images = []
    for x in A:
        for y in A:
            if gcd(y-x, N) == 1:
                u = pow(y-x, -1, N)
                B = tuple(sorted(u*(z-x) % N for z in A))
                images.append((B, B.index(u*(A[j]-x) % N)))
    return min(images)

def rank(rows):
    basis = {}
    for row in rows:
        v = list(row)
        for i in sorted(basis):
            if v[i]:
                b = basis[i]
                v = [b[i]*s-v[i]*t for s, t in zip(v, b)]
                g = gcd(*v)
                if g > 1:
                    v = [s//g for s in v]
        pivot = next((i for i, s in enumerate(v) if s), None)
        if pivot is not None:
            basis[pivot] = v
    return len(basis)

# A surviving coordinate stratum contains its all-ones-on-support point.
# Its quartic base there is a torus subgroup, of dimension |S|-1-rank.
def curve_obstruction(A, j):
    groups = defaultdict(list)
    for p in quartics:
        if p[j] == 4:
            continue  # the vertex forces this coefficient to be zero
        w = sum(a*b for a, b in zip(A, p)) % N
        support = sum(1 << i for i in indices if p[i])
        groups[w].append((p, support))
    for S in sorted(range(1, 32), key=int.bit_count, reverse=True):
        if S.bit_count() < 2:
            continue
        rows = []
        for group in groups.values():
            inside = [p for p, mask in group if mask & ~S == 0]
            if not inside:
                continue
            if len(inside) != len(group):
                break  # a quartic binomial is nowhere zero on this stratum
            b = inside[0]
            rows.extend(tuple(s-t for s, t in zip(p, b)) for p in inside[1:])
        else:
            r = rank(rows)
            if r < S.bit_count()-1:
                return tuple(i for i in indices if S >> i & 1), r
    return None

hist = Counter()
classes = Counter()
for tail in combinations(range(2, N), 3):
    A = (0, 1) + tail
    weights = Counter(sum(A[i] for i in q) % N for q in quints)
    for j in indices:
        h = len(weights) + int(weights[5*A[j] % N] > 1)
        hist[h] += 1
        if h <= 35:
            classes[(h, canonical(A, j))] += 1

print("quintic rank -> normalized marked pairs:", sorted(hist.items()))
print("screened pairs, passing pairs, passing affine classes:",
      sum(hist.values()), sum(classes.values()), len(classes))
obstruction_counts = Counter()
examples = {}
survivors = []
for (h, (A, j)), multiplicity in sorted(classes.items()):
    obstruction = curve_obstruction(A, j)
    if obstruction is None:
        survivors.append((A, j, h, multiplicity))
    else:
        S, r = obstruction
        key = (len(S), r)
        obstruction_counts[key] += multiplicity
        examples.setdefault(key, (A, j, h, S))
print("(support size, relation rank) -> rejected marked pairs:",
      sorted(obstruction_counts.items()))
print("one (A,j,h,support) per obstruction type:", sorted(examples.items()))
print("finite quartic base survivors (A,j,h,multiplicity):", survivors)
```
