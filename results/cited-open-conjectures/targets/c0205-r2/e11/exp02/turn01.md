```python
from collections import Counter
from itertools import combinations
import random
import networkx as nx
import numpy as np

def vertices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def transpose(A):
    T = [0] * len(A)
    for u, row in enumerate(A):
        for v in vertices(row):
            T[v] |= 1 << u
    return T

def reach(A, u, alive):
    seen = front = 1 << u
    while front:
        nxt = 0
        for v in vertices(front):
            nxt |= A[v]
        front = nxt & alive & ~seen
        seen |= front
    return seen

def deletion_masks(n):
    return [sum(1 << v for v in S) for k in range(4)
            for S in combinations(range(n), k)]

S15, S16 = deletion_masks(15), deletion_masks(16)
F15, F16 = (1 << 15) - 1, (1 << 16) - 1
edges = [(u, v) for u in range(16) for v in range(16) if u != v]
survivors = {(u, v): [F16 ^ s for s in S16 if s.bit_count() == 3
                       and not (s & ((1 << u) | (1 << v)))]
             for u, v in edges}

def greedy(seed):
    A = [F16 ^ (1 << u) for u in range(16)]
    T = A.copy()
    order = edges.copy()
    random.Random(seed).shuffle(order)
    for u, v in order:
        if A[u].bit_count() == 4 or T[v].bit_count() == 4:
            continue
        b = 1 << v
        common = A[u] & T[v]
        A[u] ^= b
        # A failed u-to-v test on a smaller deletion set can be padded to three.
        if common.bit_count() < 4 and any(
            not (reach(A, u, alive) & b) for alive in survivors[u, v]
            if not (common & alive)
        ):
            A[u] |= b
        else:
            T[v] ^= 1 << u
    return A

def compress(mask, labels):
    return sum(1 << j for j, v in enumerate(labels) if mask & (1 << v))

def digraph(A):
    G = nx.DiGraph()
    G.add_nodes_from(range(len(A)))
    G.add_edges_from((u, v) for u, row in enumerate(A) for v in vertices(row))
    return G

def component_families(A):
    # None means that deleting the apex and <=2 more vertices can break connectivity.
    T = transpose(A)
    sources, sinks = {}, {}
    for s in S15:
        alive = rem = F15 ^ s
        while rem:
            u = (rem & -rem).bit_length() - 1
            c = reach(A, u, rem) & reach(T, u, rem)
            if s.bit_count() <= 2 and c != alive:
                return None
            outside = alive ^ c
            if not any(T[v] & outside for v in vertices(c)):
                sources.setdefault(c, s)
            if not any(A[v] & outside for v in vertices(c)):
                sinks.setdefault(c, s)
            rem ^= c
    return sources, sinks

universe = np.arange(1 << 15, dtype=np.int32)
pop = np.array([i.bit_count() for i in range(1 << 15)], dtype=np.int16)

def hits(masks, family):
    ok = np.ones(len(masks), dtype=bool)
    for c in sorted(family, key=int.bit_count):
        ok &= (masks & c) != 0
        if not ok.any():
            break
    return ok

def blocker(family):
    ok = hits(universe, family)
    minimal = ok.copy()
    for v in range(15):
        b = 1 << v
        minimal &= ((universe & b) == 0) | ~ok[universe ^ b]
    return universe[minimal]

def direct_check(A):
    T = transpose(A)
    for s in S16:
        alive = F16 ^ s
        u = (alive & -alive).bit_length() - 1
        assert reach(A, u, alive) == reach(T, u, alive) == alive
    witnesses, removable = {}, []
    for u, row in enumerate(A):
        for v in vertices(row):
            H = A.copy()
            H[u] ^= 1 << v
            s = next((s for s in S16 if not s & ((1 << u) | (1 << v))
                      and not reach(H, u, F16 ^ s) & (1 << v)), None)
            if s is None:
                removable.append((u, v))
            else:
                witnesses[u, v] = list(vertices(s))
    return witnesses, removable

seeds = [greedy(i) for i in range(32)]
seed_scores = []
eligible = []
discarded = 0
for i, A in enumerate(seeds):
    T = transpose(A)
    score = sum(a.bit_count() == t.bit_count() == 4 for a, t in zip(A, T))
    seed_scores.append(score)
    for z in range(16):
        labels = [v for v in range(16) if v != z]
        core = [compress(A[u], labels) for u in labels]
        if any(a.bit_count() == t.bit_count() == 3
               for a, t in zip(core, transpose(core))):
            discarded += 1
            continue
        eligible.append((score, i, z, core, compress(A[z], labels),
                         compress(T[z], labels)))

chosen, graphs = [], []
for entry in sorted(eligible, key=lambda x: x[:3]):
    G = digraph(entry[3])
    if not any(nx.is_isomorphic(G, H) for H in graphs):
        chosen.append(entry)
        graphs.append(G)
        if len(chosen) == 8:
            break

print("seed (4,4) histogram:", sorted(Counter(seed_scores).items()),
      "punctures discarded for (3,3):", discarded, "eligible:", len(eligible),
      "selected (score,seed,z):", [x[:3] for x in chosen], flush=True)

def degree_mask(rows, d):
    return sum(1 << u for u, row in enumerate(rows) if row.bit_count() == d)

tot_pairs = tot_feasible = feasible_cores = 0
global_min = None
for score, seed, z, A, seed_out, seed_in in chosen:
    sources, sinks = component_families(A)
    O, I = blocker(sources), blocker(sinks)  # z->core, core->z
    assert (O == seed_out).any() and (I == seed_in).any()
    assert pop[O].min() >= 4 and pop[I].min() >= 4
    T = transpose(A)
    assert np.all((O & degree_mask(T, 3)) == degree_mask(T, 3))
    assert np.all((I & degree_mask(A, 3)) == degree_mask(A, 3))
    low_in = (degree_mask(T, 3) & O) | (degree_mask(T, 4) & ~O)
    low_out = (degree_mask(A, 3) & I) | (degree_mask(A, 4) & ~I)
    bad = pop[low_in[:, None] & low_out[None, :]]
    bad += (pop[O] == 4)[:, None] & (pop[I] == 4)[None, :]
    oi, ii = np.nonzero(bad == 0)
    hist = np.bincount(bad.ravel())
    tot_pairs += bad.size
    tot_feasible += len(oi)
    feasible_cores += int(len(oi) > 0)
    print("seed,z:", (seed, z), "source/sink masks:", (len(sources), len(sinks)),
          "minimal out/in sets:", (len(O), len(I)),
          "(number of (4,4) vertices, pairs):",
          [(j, int(h)) for j, h in enumerate(hist) if h], flush=True)
    if not len(oi):
        continue

    # For each core arc e, recompute the exact apex conditions on G-e.
    # This tests every feasible attachment pair at once for that same arc.
    counts = np.zeros(len(oi), dtype=np.int16)
    for u, row in enumerate(A):
        for v in vertices(row):
            H = A.copy()
            H[u] ^= 1 << v
            fam = component_families(H)
            if fam is not None:
                counts += hits(O, fam[0])[oi] & hits(I, fam[1])[ii]
    j = int(counts.argmin())
    best = int(counts[j])
    global_min = best if global_min is None else min(global_min, best)
    o, i = int(O[oi[j]]), int(I[ii[j]])
    D = [row | (((i >> u) & 1) << 15) for u, row in enumerate(A)] + [o]
    w, removable = direct_check(D)
    assert len(removable) == best and all(15 not in e for e in removable)
    print("removable-core-arc histogram:", sorted(Counter(map(int, counts)).items()),
          "best out/in masks:", (o, i), "removable:", removable, flush=True)
    if best == 0:
        arc_list = [(u, v) for u, row in enumerate(D) for v in vertices(row)]
        degrees = [(t.bit_count(), a.bit_count()) for t, a in zip(transpose(D), D)]
        assert (4, 4) not in degrees and set(w) == set(arc_list)
        print("COUNTEREXAMPLE labels 0..15, apex=15; arcs:", arc_list,
              "degrees (in,out):", degrees, "strong deletion tests:", len(S16),
              "arc separators:", w, flush=True)

print("TOTAL cores:", len(chosen), "minimal attachment pairs:", tot_pairs,
      "cores with no-(4,4) pairs:", feasible_cores, "such pairs:", tot_feasible,
      "minimum removable core arcs (None=empty feasible set):", global_min)
```
