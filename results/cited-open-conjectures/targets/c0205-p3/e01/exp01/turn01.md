```python
from itertools import combinations
from collections import Counter
import hashlib
import random

rng = random.Random(261014979)
V = tuple(range(8))
I, O = (0, 1, 2), (3, 4, 5)
E = [(u, v) for u in V for v in V if u != v]
idx = {e: j for j, e in enumerate(E)}
ids = list(range(len(E)))

# Exact fan cuts: a set U can escape through its internal out-neighbors
# or its own distinct seam exits. Require at least three in total.
# Reverse the condition for input fans. Zero-length port paths count.
cuts = set()
for bits in range(1, 256):
    U = {v for v in V if bits >> v & 1}
    outside = set(V) - U
    for ports, reverse in ((O, False), (I, True)):
        t = len(U.intersection(ports))
        if t == 3:
            continue
        for S in combinations(sorted(outside), 2 - t):
            W = outside.difference(S)
            c = sum(1 << idx[(v, u) if reverse else (u, v)]
                    for u in U for v in W)
            assert c
            cuts.add(c)

minimal_cuts = []
for c in sorted(cuts, key=lambda x: (x.bit_count(), x)):
    if not any(d & c == d for d in minimal_cuts):
        minimal_cuts.append(c)
cover = [sum(1 << j for j, c in enumerate(minimal_cuts) if c >> i & 1)
         for i in ids]
ALL = (1 << len(minimal_cuts)) - 1
print("distinct cuts, inclusion-minimal cuts:", len(cuts), len(minimal_cuts))

def minimize(order):
    suffix = [0] * 57
    for j in range(55, -1, -1):
        suffix[j] = suffix[j + 1] | cover[order[j]]
    kept, hit = 0, 0
    for j, i in enumerate(order):
        if hit | suffix[j + 1] != ALL:
            kept |= 1 << i
            hit |= cover[i]
    assert hit == ALL
    return kept

outmask = [sum(1 << j for j, (u, v) in enumerate(E) if u == x) for x in V]
inmask = [sum(1 << j for j, (u, v) in enumerate(E) if v == x) for x in V]

def degrees(g):
    return [((g & inmask[x]).bit_count() + (x in I),
             (g & outmask[x]).bit_count() + (x in O)) for x in V]

best = 9
archive = {s: [] for s in range(9)}
members = set()
stats = {}
for mode, count in (("uniform", 6000), ("degree-biased", 16000),
                    ("mutated", 50000)):
    hist = Counter()
    for trial in range(count):
        if mode == "uniform":
            order = rng.sample(ids, 56)
        elif mode == "degree-biased":
            H = set(rng.sample(V, rng.choice((3, 4, 4, 5))))
            weights = [rng.uniform(-1, 1) for _ in range(4)]
            order = sorted(ids, key=lambda i:
                           weights[2 * (E[i][0] in H) + (E[i][1] in H)]
                           + rng.random() * 1.4)
        else:
            pool = archive[best]
            if best < 8 and archive[best + 1] and rng.random() < 0.18:
                pool = archive[best + 1]
            parent = rng.choice(pool)
            old = [i for i in ids if parent >> i & 1]
            unused = [i for i in ids if not (parent >> i & 1)]
            rng.shuffle(unused)
            m = rng.randint(2, min(len(unused), 16))
            middle = old + unused[:m]
            rng.shuffle(middle)
            order = unused[m:] + middle
        g = minimize(order)
        score = degrees(g).count((3, 3))
        hist[score] += 1
        if score < best:
            best, winner, winning_order = score, g, order[:]
        if g not in members and score <= best + 1:
            bucket = archive[score]
            if len(bucket) < 160:
                bucket.append(g)
                members.add(g)
            elif rng.random() < 0.08:
                j = rng.randrange(len(bucket))
                members.remove(bucket[j])
                bucket[j] = g
                members.add(g)
        if best == 0:
            break
    stats[mode] = dict(sorted(hist.items()))
    if best == 0:
        break

print("histograms: joint vertices per chamber -> orders", stats)
print("best:", best, "internal row masks:",
      [sum(1 << v for v in V if (u, v) in idx and winner >> idx[u, v] & 1)
       for u in V])
print("winning order (arc IDs, lexicographic starting at zero):", winning_order)
print("degrees (in,out):", degrees(winner))

# Independent certificate on the actual 24 vertices: two rooted trees for
# every allowed vertex deletion, and a tail-to-head blocker per arc orbit.
A = set()
for c in range(3):
    A.update((8*c + u, 8*c + v) for i, (u, v) in enumerate(E)
             if winner >> i & 1)
    A.update((8*c + o, 8*((c+1) % 3) + i) for o, i in zip(O, I))
adj = [sorted(v for u, v in A if u == x) for x in range(24)]
rev = [sorted(u for u, v in A if v == x) for x in range(24)]
faults = [s for t in range(3) for s in combinations(range(24), t)]

def tree(rows, root, s, missing=None):
    parent = [-2] * 24
    parent[root] = -1
    queue = [root]
    for u in queue:
        for v in rows[u]:
            if parent[v] == -2 and v not in s and (u, v) != missing:
                parent[v] = u
                queue.append(v)
    return tuple(parent)

trees = {}
for s in faults:
    r = next(v for v in range(24) if v not in s)
    trees[s] = tuple(tree(rows, r, s) for rows in (adj, rev))
    assert all(p.count(-2) == len(s) for p in trees[s])
blockers = {}
for u, v in sorted(e for e in A if e[0] < 8):
    for s in faults:
        if u not in s and v not in s and tree(adj, u, s, (u, v))[v] == -2:
            blockers[u, v] = s
            break
    assert (u, v) in blockers, ("noncritical arc", u, v)
assert len(A) == 3 * len(blockers)
print("global vertices, arcs, fault sets, spanning trees, joint vertices:",
      24, len(A), len(faults), 2*len(trees), 3*best)
print("tree digest (fault order 0/1/2, lexicographic, out then in, parent+2):",
      hashlib.sha256(bytes(x+2 for s in faults for p in trees[s] for x in p)).hexdigest())
print("arc -> deleted vertices blocking tail from head (rotate by +8 mod 24):",
      blockers)
```
