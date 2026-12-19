```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from tempfile import mkdtemp
from pathlib import Path
import pickle

work = Path(mkdtemp(prefix="kg93_", dir="."))
T = list(combinations(range(1, 10), 3))
n = len(T)
I = {t: i for i, t in enumerate(T)}
B = [1 << i for i in range(n)]
U = (1 << n) - 1
L = [sum(1 << x for x in t) for t in T]
N = [sum(B[j] for j in range(n) if not a & L[j]) for a in L]
a, b = I[(1,2,3)], I[(4,5,6)]
W = U & ~(N[a] | N[b] | B[a] | B[b])

def bits(m):
    while m:
        z = m & -m
        yield z.bit_length() - 1
        m ^= z

def cycles(h, edge=None):
    def extend(path, available):
        s, v = path[0], path[-1]
        cand = N[v] & available
        for w in bits(cand):
            p = path + (w,)
            if N[s] & B[w]:
                if len(p) >= 4 and (edge is not None or p[1] < w):
                    yield p
            elif len(p) < 6:
                yield from extend(p, available & ~N[v] & ~B[w])
    if edge is not None:
        s, v = edge
        yield from extend((s,v), h & ~B[s] & ~B[v])
    else:
        for s in bits(h):
            higher = h & ~((B[s] << 1) - 1)
            for v in bits(N[s] & higher):
                yield from extend((s,v), higher & ~B[v])

def mask(p):
    return sum(B[i] for i in p)

outside = {mask(p): p for p in cycles(W)}
through = {mask(p): p for p in cycles(U, (a,b)) if len(p) == 6}
group = []
for p,q,r in product(permutations((1,2,3)), permutations((4,5,6)), permutations((7,8,9))):
    for g in [(0,)+p+q+r, (0,)+q+p+r]:
        group.append([B[I[tuple(sorted(g[x] for x in t))]] for t in T])

def orbits(d):
    unseen = set(d)
    reps = []
    while unseen:
        m = min(unseen)
        p = d[m]
        orb = {sum(g[i] for i in p) for g in group}
        assert orb <= unseen
        unseen.difference_update(orb)
        reps.append((p, len(orb)))
    return reps

outer_reps = orbits(outside)
root_reps = orbits(through)
def signature(p):
    orders = [q[j:] + q[:j] for q in (p, p[::-1]) for j in range(len(p))]
    return min(tuple(sorted(sum(1 << i for i,v in enumerate(q) if x in T[v])
                            for x in range(1,10))) for q in orders)

global_classes = defaultdict(list)
for p, size in root_reps:
    global_classes[signature(p)].append((p,size))

print("scratch", work, "host", n, "degree", N[0].bit_count(),
      "edge-exterior", W.bit_count(), "edge stabilizer", len(group))
print("exterior holes by order:", sorted(Counter(map(len, outside.values())).items()))
print("exterior hole orbits:", sorted(Counter(len(p) for p,_ in outer_reps).items()))
print("C6 through fixed edge:", len(through), "rooted orbits", len(root_reps),
      "unrooted orbits", len(global_classes))

# Every connected P6-free graph without a C6 is (C6,C7,...)-free,
# hence 3-cop-win by the long-hole theorem quoted in the question.
# Quantify the extra restriction of putting the fixed edge on a required C6.
def domain(p):
    m = mask(p)
    for v in bits(U ^ m):
        ns = [i for i,w in enumerate(p) if N[v] & B[w]]
        if len(ns) == 1 or (len(ns) == 2 and (ns[1]-ns[0]) in (1,5)):
            continue  # these and only these create a P6 with five cycle vertices
        m |= B[v]
    return m

sizes = Counter()
best = Counter()
for cls in global_classes.values():
    opts = []
    for p,_ in cls:
        d = domain(p)
        opts.append(sum(not (m & ~d) for m in outside))
    best[min(opts)] += 1
    sizes[domain(cls[0][0]).bit_count()] += 1
print("single-extension domain size histogram:", sorted(sizes.items()))
print("best edge: exterior hole counts after single-vertex filter "
      "(count: number of unrooted C6 types):", sorted(best.items()))
with (work/"seeds.pkl").open("xb") as f:
    pickle.dump((T,N,a,b,outer_reps,root_reps,dict(global_classes),outside), f)
```
