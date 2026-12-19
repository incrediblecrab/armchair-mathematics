```python
from itertools import combinations, permutations, product
from collections import Counter

a = (1, 1, -1, -1)
I = range(4)
edges = tuple((i, j) for i in I for j in I if i != j)
full = (1 << len(edges)) - 1

def matchings(allowed, target):
    for n in range(5):
        for E in combinations(allowed, n):
            cells = [edges[t] for t in E]
            if len({i for i, j in cells}) != n or len({j for i, j in cells}) != n:
                continue
            if sum(a[i] * a[j] for i, j in cells) == target:
                yield sum(1 << t for t in E)

opts = [list(matchings([t for t, e in enumerate(edges) if k not in e],
                       a[k] - a[k]**2)) for k in I]
outside = [m for m in matchings(range(len(edges)), 0) if m]

def partitions(left):
    if not left:
        yield ()
        return
    pivot = left & -left
    for m in outside:
        if m & pivot and m & left == m:
            for tail in partitions(left ^ m):
                yield (m,) + tail

def make_table(blocks):
    T = [None] * 16
    for i in I:
        T[5*i] = i
    for t, (i, j) in enumerate(edges):
        hits = [k for k, m in enumerate(blocks) if (m >> t) & 1]
        assert len(hits) == 1
        T[4*i+j] = hits[0]
    coeff = [0] * len(blocks)
    for i, j in product(I, repeat=2):
        coeff[T[4*i+j]] += a[i]*a[j]
    assert coeff == list(a) + [0]*(len(blocks)-4)
    return tuple(T)

def canonical(T):
    images = []
    for pos in permutations((0, 1)):
        for neg in permutations((2, 3)):
            pi = pos + neg  # new support labels -> old support labels
            names = {old: new for new, old in enumerate(pi)}
            images.append(tuple(names.setdefault(T[4*pi[i] + pi[j]], len(names))
                                for i, j in product(I, repeat=2)))
    return min(images)

def single_triple_conflict(T):
    D = {(i, j): T[4*i+j] for i, j in product(I, repeat=2)}
    D.update({(i, i): i for i in range(max(T)+1)})
    for x, y, z in product(I, repeat=3):
        L = (D[x,y], z)
        R = (D[x,z], D[y,z])
        if L == R:
            continue
        cert = ((x,y,z), L, R)
        if L in D and R in D and D[L] != D[R]:
            return ("unequal known outputs", cert + ((D[L], D[R]),))
        if L[0] == R[0] or L[1] == R[1]:
            return ("direct cancellation", cert)
        for known, forced in ((L,R), (R,L)):
            if known not in D:
                continue
            for other, value in D.items():
                if value == D[known] and other != forced:
                    if other[0] == forced[0] or other[1] == forced[1]:
                        return ("forced repetition", cert + ((forced, other, value),))
    return None

totals = Counter()
by_outside = Counter()
orbits = set()
for m in product(*opts):
    used = m[0] | m[1] | m[2] | m[3]
    if used.bit_count() != sum(b.bit_count() for b in m):
        continue
    totals["supported tuples"] += 1
    completions = list(partitions(full ^ used))
    totals["tuples with outside partition"] += bool(completions)
    for extra in completions:
        T = make_table(m + extra)
        totals["distinct labeled partial tables"] += 1
        by_outside[len(extra)] += 1
        orbits.add(canonical(T))

rejected = Counter()
examples = {}
remaining = []
for T in sorted(orbits):
    cert = single_triple_conflict(T)
    if cert is None:
        remaining.append(T)
    else:
        why, witness = cert
        rejected[why] += 1
        examples.setdefault(why, (T, witness))

print("All labeled signed systems:", dict(totals))
print("Partial tables by number of outside symbols:", sorted(by_outside.items()))
print("Sign-preserving orbits:", len(orbits))
print("Orbit rejections by one right-distributivity triple:", dict(rejected))
print("Example certificates (row-major table; xyz, left cell, right cell, conflict):", examples)
print("Orbits requiring more than one triple:", len(remaining), remaining[:3])
```
