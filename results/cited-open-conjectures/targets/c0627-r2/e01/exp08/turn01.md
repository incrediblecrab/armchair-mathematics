```python
from itertools import combinations, product
from collections import Counter
import numpy as np

E = list(combinations(range(6), 2))
H = np.array([h for h in product(range(5), repeat=6) if sum(h) == 10], dtype=np.int16)
P = np.array(list(product(range(3), repeat=6)), dtype=np.int16)  # 0=R, 1=S, 2=T
D = (P == 1).astype(np.int16) - (P == 2)
Y = H @ D.T
A = np.array([[int(v in e) for e in E] for v in range(6)], dtype=np.int16)
B = np.array([((P[:, u] == 2) & (P[:, v] != 1)).astype(np.int16)
              + ((P[:, v] == 2) & (P[:, u] != 1)) for u, v in E]).T
rmasks = (P == 0) @ (1 << np.arange(6))
tmasks = (P == 2) @ (1 << np.arange(6))
rclasses = [(r, np.flatnonzero(rmasks == r)) for r in range(64)]
parity = np.array([(H[:, [v for v in range(6) if m >> v & 1]].sum(axis=1) % 2)
                   for m in range(64)], dtype=np.int16)
pools = np.arange(len(H))

def factors(cap, q, pool=pools):
    c = np.array(cap, dtype=np.int16)
    ids = pool[np.all(q * H[pool] <= A @ c, axis=1)]
    if not len(ids):
        return ids
    delta = q * Y[ids] + B @ c
    keep = (delta >= 0).all(axis=1)
    ids, delta = ids[keep], delta[keep]
    if not len(ids):
        return ids
    adj = [0] * 6
    odd = [0] * 6
    for (u, v), a in zip(E, cap):
        if a:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        if a % 2:
            odd[u] |= 1 << v
            odd[v] |= 1 << u
    alive = np.ones(len(ids), dtype=bool)
    for r, cols in rclasses:
        rem, comps = r, []
        while rem:
            w = rem & -rem
            comp = 0
            while w:
                bit = w & -w
                comp |= bit
                w = (w | (adj[bit.bit_length()-1] & rem)) & ~comp
            comps.append(comp)
            rem ^= comp
        # delta has the parity of the number of odd components. Thus for
        # zero or one component, delta >= 0 already is the exact test.
        if len(comps) < 2:
            continue
        tau = np.zeros((len(ids), len(cols)), dtype=np.int16)
        for comp in comps:
            boundary = 0
            for v in range(6):
                if comp >> v & 1:
                    boundary ^= odd[v]
            cut = np.array([(boundary & int(t)).bit_count() % 2 for t in tmasks[cols]])
            tau += parity[comp, ids, None] ^ cut
        alive &= (delta[:, cols] >= tau).all(axis=1)
    return ids[alive]

gens = []
for k in range(5):
    perm = list(range(6))
    perm[k], perm[k+1] = perm[k+1], perm[k]
    gens.append([E.index(tuple(sorted((perm[u], perm[v])))) for u, v in E])

def orbits(mark):
    seen = set()
    for missing in combinations(range(15), 5):
        for distinguished in (missing if mark else [None]):
            pat = tuple(2 if i not in missing else int(i == distinguished) for i in range(15))
            if pat in seen:
                continue
            orbit, stack = {pat}, [pat]
            while stack:
                a = stack.pop()
                for g in gens:
                    b = tuple(a[i] for i in g)
                    if b not in orbit:
                        orbit.add(b)
                        stack.append(b)
            seen.update(orbit)
            yield pat, len(orbit)

ordinary, marked = list(orbits(False)), list(orbits(True))
print("profiles", len(H), "orbits and labeled sizes",
      [(len(o), sum(w for _, w in o)) for o in (ordinary, marked)])
hardest = None
for q in (9, 27, 81):
    for name, patterns in (("ten-full core", ordinary), ("ten-full five-ones", ordinary),
                           ("ten-full one-five", marked)):
        hist = Counter()
        for pat, w in patterns:
            cap = tuple(q-1 if x == 2 else 1 if name.endswith("five-ones")
                        else 5 if x == 1 else 0 for x in pat)
            ids = factors(cap, q)
            hist[len(ids)] += w
            if q == 9 and name != "ten-full core" and (hardest is None or len(ids) < hardest[0]):
                hardest = (len(ids), cap, ids)
        print(q, name, "labeled failures", hist[0], "profile range", (min(hist), max(hist)),
              "weighted profile sum", sum(i*w for i,w in hist.items()), flush=True)
count, cap, ids = hardest
print("hardest threshold instance at 9:", count, cap)
if count:
    one = ids[:1]
    x = list(cap)
    for e in range(15):
        lo, hi = 0, x[e]
        while lo < hi:
            mid = (lo + hi) // 2
            x[e] = mid
            if len(factors(x, 9, one)):
                hi = mid
            else:
                lo = mid + 1
        x[e] = lo
    assert sum(x) == 45 and np.array_equal(A @ x, 9 * H[one[0]])
    print("lexicographic-edge witness", x, "degrees", (A @ x).tolist())
```
