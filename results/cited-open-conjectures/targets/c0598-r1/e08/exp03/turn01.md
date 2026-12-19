```python
from itertools import permutations
from collections import Counter
from functools import reduce
from operator import or_
from time import monotonic

start = monotonic()
S5 = list(permutations(range(5)))
G = [p for p in S5 if sum(p[i] > p[j] for i in range(5)
                           for j in range(i + 1, 5)) % 2 == 0]
idx = {p: i for i, p in enumerate(G)}
def mul(p, q):
    return tuple(p[j] for j in q)
def inv(p):
    return tuple(p.index(j) for j in range(5))
def conj(p, q):
    return mul(mul(p, q), inv(p))
M = [[idx[mul(p, q)] for q in G] for p in G]
I = [idx[inv(p)] for p in G]
h = (1, 2, 0, 3, 4)
H = [idx[conj(h, p)] for p in G]
V = (1 << 60) - 1
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b
def bitset(xs):
    return reduce(or_, (1 << x for x in xs), 0)

parts = []
unused = set(range(1, 60))
while unused:
    x = min(unused)
    part = {x, H[x], H[H[x]], I[x], H[I[x]], H[H[I[x]]]}
    assert part <= unused
    unused -= part
    parts.append(sorted(part))
assert len(parts) == 13 and len({min(x, I[x]) for x in range(1, 60)}) == 37
part_of = {x: j for j, part in enumerate(parts) for x in part}
perms = set()
for p in S5:
    if conj(p, h) in (h, inv(h)):
        perm = tuple(part_of[idx[conj(p, G[a[0]])]] for a in parts)
        assert all({idx[conj(p, G[x])] for x in a} == set(parts[j])
                   for a, j in zip(parts, perm))
        perms.add(perm)
classes = {}
for m in range(8192):
    if m not in classes:
        orbit = {bitset(p[j] for j in bits(m)) for p in perms}
        assert min(orbit) == m
        classes.update(dict.fromkeys(orbit, m))
weights = Counter(classes.values())
print("parts (least vertex ID, size):", [(a[0], len(a)) for a in parts],
      "mask orbits:", len(weights), flush=True)

translations = [[bitset(M[g][x] for x in part) for g in range(60)]
                for part in parts]
sub5 = set()
for x in range(1, 60):
    subgroup = {0}
    y = x
    while y not in subgroup:
        subgroup.add(y)
        y = M[y][x]
    if len(subgroup) == 5:
        sub5.add(tuple(sorted(subgroup)))
assert len(sub5) == 6

def path8(A):
    first = [x for x in bits(A[0]) if x == min(x, H[x], H[H[x]])]
    def extend(v, free, need):
        cand = A[v] & free
        if not cand:
            return None
        if need == 1:
            return (v, (cand & -cand).bit_length() - 1)
        later = free & ~A[v]
        if later.bit_count() < need - 1:
            return None
        for w in bits(cand):
            if A[w] & later:
                tail = extend(w, later, need - 1)
                if tail is not None:
                    return (v,) + tail
        return None
    free = V & ~(1 | A[0])
    for w in first:
        tail = extend(w, free, 6)
        if tail is not None:
            P = (0,) + tail
            assert len(set(P)) == len(P) == 8
            assert all(bool(A[P[i]] & (1 << P[j])) == (j == i + 1)
                       for i in range(8) for j in range(i + 1, 8))
            return P
    return None

def minimum_cover(N, target, centers, cap):
    def search(miss, k):
        if not miss:
            return ()
        if not k:
            return None
        if k == 1:
            opts = centers
            for v in bits(miss):
                opts &= N[v]
                if not opts:
                    return None
            return ((opts & -opts).bit_length() - 1,)
        pivot = min(bits(miss), key=lambda v: (N[v] & centers).bit_count())
        opts = sorted(bits(N[pivot] & centers),
                      key=lambda x: (miss & N[x]).bit_count(), reverse=True)
        for x in opts:
            tail = search(miss & ~N[x], k - 1)
            if tail is not None:
                return (x,) + tail
        return None
    for k in range(cap + 1):
        ans = search(target, k)
        if ans is not None:
            assert set(ans) <= set(bits(centers))
            assert not (target & ~reduce(or_, (N[x] for x in ans), 0))
            return ans
    return None

outcomes = Counter()
joint = Counter()
degree = Counter()
examples = {}
unresolved = []
for number, (m, weight) in enumerate(sorted(weights.items()), 1):
    A = [0] * 60
    for j in bits(m):
        A = [a | b for a, b in zip(A, translations[j])]
    seen = front = 1
    while front and seen != V:
        front = reduce(or_, (A[v] for v in bits(front)), 0) & ~seen
        seen |= front
    if seen != V:
        outcomes["disconnected"] += weight
    elif path8(A) is not None:
        outcomes["induced P8"] += weight
    else:
        outcomes["connected P8-free"] += weight
        N = [a | (1 << v) for v, a in enumerate(A)]
        U = next((u for u in sorted(sub5) if reduce(or_, (N[x] for x in u)) == V), None)
        # Any nonempty dominating set translates to one containing 0.
        tail = minimum_cover(N, V & ~N[0], V & ~1, 4)
        D = None if tail is None else (0,) + tail
        E = minimum_cover(N, N[0], V & ~1, 5)
        gamma = 6 if D is None else len(D)
        escape = 6 if E is None else len(E)
        joint[gamma, escape, U is not None] += weight
        degree[A[0].bit_count()] += weight
        examples.setdefault((gamma, escape), (m, A[0].bit_count(), D, E, U))
        if D is None:
            unresolved.append((m, weight, escape))
    if number % 512 == 0:
        print("progress", number, dict(outcomes), "seconds", round(monotonic()-start,1),
              flush=True)
assert sum(outcomes.values()) == 8192
print("outcomes", dict(outcomes))
print("survivors by degree", sorted(degree.items()))
print("survivors by (domination minimum, escape minimum, order-5 subgroup dominates); 6 means >=6:",
      sorted(joint.items()))
print("examples (gamma,escape): (mask,degree,D,E,U)", sorted(examples.items()))
print("no dominating five-set (canonical mask, multiplicity, capped escape minimum):", unresolved)
```
