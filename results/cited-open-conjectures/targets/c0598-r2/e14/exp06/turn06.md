```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

V = tuple(combinations(range(1, 8), 3))
def mask(it):
    return sum(1 << i for i in it)
def ids(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
M = list(map(mask, V))
D = [mask(j for j, y in enumerate(M) if not x & y) for x in M]
F = (1 << 35) - 1

# Independently replay the cut-only contradiction without a SAT solver.
omit = {V.index(t) for t in ((1,2,3),(1,2,4),(1,5,6),(4,5,6))}
core = sorted(set(range(35)) - omit)
pairs = list(combinations(range(6), 2))
edge = {p: 1 << j for j,p in enumerate(pairs)}
cuts = [sum(edge[i,j] for i,j in pairs if ((s>>i)^(s>>j)) & 1)
        for s in range(64)]
lookup = {}
for p in permutations(range(6)):
    if p[0] < p[-1]:
        path = sum(edge[tuple(sorted(e))] for e in zip(p,p[1:]))
        for s,c in enumerate(cuts):
            lookup.setdefault(path^c,set()).add(s)
obstructions = {}
for q in combinations(core, 6):
    e = sum(edge[i,j] for i,j in pairs if D[q[i]] >> q[j] & 1)
    if e in lookup:
        obstructions[mask(q)] = tuple(mask(q[i] for i in ids(s)) for s in lookup[e])
assert len(obstructions) == 10483

# Choose an order that exposes path constraints early. The prefix table
# contains every still-legal assignment, not a sample or orbit estimate.
order = []
used = 0
while len(order) < len(core):
    priority = {v:[0]*6 for v in core if not used >> v & 1}
    for q in obstructions:
        rem = q & ~used
        size = rem.bit_count()
        for v in ids(rem):
            priority[v][size-1] += 1
    v = max(priority, key=priority.get)
    order.append(v)
    used |= 1 << v
pos = {v:i for i,v in enumerate(order)}
def relabel(q):
    return mask(pos[v] for v in ids(q))
ending = [[] for _ in order]
for q,patterns in obstructions.items():
    u = relabel(q)
    ending[u.bit_length()-1].append((np.uint32(u),tuple(map(relabel,patterns))))

w = np.array([0],dtype=np.uint32)
counts = []
rejected = 0
for i in range(len(order)):
    if i:  # First vertex on shore zero, quotienting by global shore exchange.
        w = np.concatenate((w, w | np.uint32(1 << i)))
    before = len(w)
    for u,patterns in ending[i]:
        if not len(w):
            break
        restriction = w & u
        keep = np.ones(len(w),dtype=bool)
        for z in patterns:
            keep &= restriction != np.uint32(z)
        w = w[keep]
    counts.append(len(w))
    rejected += (before-len(w)) << (len(order)-1-i)
print("core prefix order:", ["".join(map(str,V[i])) for i in order])
print("exact P6-free prefix-cut counts:",counts)
print("excluded complete cuts modulo shore exchange:",rejected,"of",1<<30,flush=True)
assert rejected == 1<<30 and not len(w)

# Replay the all-orders three-cop certificate. Turn 3 excluded minimum
# opposite base degree >=3. Let b have opposite base degree d<=2. Guard
# b and an opposite base neighbor a if one exists, else any opposite a.
# Enumerate maximal residuals outside N[a] union N[b]; actual deletions
# and assignments to shores can only remove vertices from these templates.
templates = Counter()
for b in range(35):
    for a in range(35):
        if a == b:
            continue
        across = bool(D[b] >> a & 1)
        R = D[a] & ~D[b] & ~mask((a,b))  # residual on b's shore
        lefts = [0]
        if across:
            lefts.extend(1<<v for v in ids(D[b] & ~(1<<a)))
        for L in lefts:                    # residual on a's shore
            d = int(across) + L.bit_count()
            assert not L & R
            own = L | (1 << a)
            live = own | R | (1 << b)
            E = [(D[i] ^ ((live & ~own) if own>>i&1 else own)) & live
                 for i in range(35)]
            residual = live & ~(E[a] | E[b] | mask((a,b)))
            assert residual == R | L
            assert (D[b] & own).bit_count() == d
            assert all(not (E[v] & R) for v in ids(R))
            assert all((E[v] & residual) == R for v in ids(L))
            edges = sum((E[v] & residual).bit_count() for v in ids(residual))//2
            templates[d,residual.bit_count(),edges] += 1
print("maximal guard templates (low degree, residual order, residual edges):",
      sorted(templates.items()))
print("every residual independent or a star; one mobile cop suffices:",
      all(e==0 or e==n-1 for d,n,e in templates))
```
