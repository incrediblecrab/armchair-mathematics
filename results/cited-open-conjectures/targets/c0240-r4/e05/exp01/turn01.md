```python
from collections import Counter
from itertools import combinations
from math import comb, gcd

TARGET = 129

def rot(x, t, n):
    return ((x << t) & ((1 << n) - 1)) | (x >> (n - t))

def subsets(x):
    y = x
    while True:
        yield y
        if not y:
            return
        y = (y - 1) & x

def positions(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def affine_classes(n):
    seen = set()
    units = [u for u in range(n) if gcd(u, n) == 1]
    for pts in combinations(range(n), 7):
        d = sum(1 << x for x in pts)
        if d in seen:
            continue
        orbit = set()
        for u in units:
            e = sum(1 << ((u*x) % n) for x in pts)
            orbit.update(rot(e, t, n) for t in range(n))
        assert not (orbit & seen)
        seen.update(orbit)
        yield d, len(orbit)
    assert len(seen) == comb(n, 7)

def clique(profiles, weight, need, stats):
    # Equal witness profiles are mutually compatible twins, with multiplicity weight.
    p = sorted(profiles, key=lambda a: (-weight[a], a))
    w = [weight[a] for a in p]
    adj = [sum(1 << j for j, b in enumerate(p) if i != j and a & b)
           for i, a in enumerate(p)]

    def search(pool, k):
        stats["clique_nodes"] += 1
        if k <= 0:
            return []
        uncolored = pool
        order, bounds = [], []
        bound = 0
        while uncolored:
            available = uncolored
            max_weight = 0
            while available:
                bit = available & -available
                i = bit.bit_length() - 1
                uncolored ^= bit
                available = (available ^ bit) & ~adj[i]
                max_weight = max(max_weight, w[i])
                order.append(i)
                bounds.append(bound + max_weight)
            bound += max_weight
        # Each color is pairwise incompatible: at most its maximum weight can count.
        for i, ub in zip(reversed(order), reversed(bounds)):
            if ub < k:
                return None
            pool ^= 1 << i
            tail = search(pool & adj[i], k - w[i])
            if tail is not None:
                return [p[i]] + tail
        return None

    return search((1 << len(p)) - 1, need)

def census(n):
    stats = Counter()
    overlaps = Counter()
    largest = None
    for d, orbit_size in affine_classes(n):
        blocks = list(dict.fromkeys(rot(d, t, n) for t in range(n)))
        m = len(blocks)
        assert all(blocks[t % m] == rot(d, t, n) for t in range(n))
        h = max((d & b).bit_count() for b in blocks[1:])
        overlaps[h] += 1
        stats["classes"] += 1
        stats["labelled"] += orbit_size
        stats["periodic_classes"] += (m < n)
        # Also process the low-overlap classes; no untested overlap cutoff.
        W = {}
        for i, b in enumerate(blocks):
            for x in subsets(b):
                W[x] = W.get(x, 0) | (1 << i)
        weights = Counter(W.values())
        stats["unique_holes_across_reps"] += sum(
            v for a, v in weights.items() if a.bit_count() == 1)
        eligible = {a: v for a, v in weights.items() if a.bit_count() >= 3}
        roots_before = stats["clique_roots"]

        for a in weights:
            # One anchor per translation orbit of witness profiles.
            if not (a & 1) or a != min(rot(a, t, m) for t in range(m)):
                continue
            k = a.bit_count()
            if k == 1:
                continue
            if k == 2:
                i, j = positions(a)
                A, E = blocks[i], blocks[j]
                C = A & E
                assert W[C] == a
                L, R = A ^ C, E ^ C
                bij = dict(zip(sorted(subsets(L)), sorted(subsets(R)), strict=True))
                # Union of a matched pair contains C and spills out of both A and E.
                for u, v in bij.items():
                    if u:
                        for c in subsets(C):
                            assert not (W[u | c] & W[v | (C ^ c)])
                stats["two_witness_matchings"] += 1
                stats["single_exchange_matchings"] += (h == 6)
                continue

            # If a has minimum witness count in the family, these are all possible members.
            pool = [b for b in eligible if b & a and b.bit_count() >= k]
            capacity = sum(eligible[b] for b in pool)
            stats["min_witness_anchor_orbits"] += 1
            if largest is None or capacity > largest[0]:
                largest = capacity, tuple(positions(d)), tuple(positions(a))
            if capacity < TARGET:
                stats["count_pruned"] += 1
                continue
            stats["clique_roots"] += 1
            hit = clique([b for b in pool if b != a], eligible,
                         TARGET - eligible[a], stats)
            if hit is None:
                continue
            chosen = set(hit + [a])
            holes = {x for x in W if W[x] in chosen}
            maxima = sorted(x for x in holes
                            if not any(x != y and (x & y) == x for y in holes))
            closure = set().union(*(set(subsets(x)) for x in maxima))
            shifts = []
            for j, y in enumerate(maxima):
                row = []
                for x in maxima[:j+1]:
                    common = W[x] & W[y]
                    t = next(positions(common))
                    assert ((x | y) & ~rot(d, t, n)) == 0
                    row.append(t)
                shifts.append(row)
            assert holes <= closure and len(closure) >= TARGET
            print("COUNTEREXAMPLE n, D:", n, tuple(positions(d)))
            print("maximal holes, residue lists:", [tuple(positions(x)) for x in maxima])
            print("covering shifts, lower triangular including diagonal:", shifts)
            print("exact down-closure size:", len(closure), flush=True)
            return True
        stats["classes_requiring_clique"] += (stats["clique_roots"] > roots_before)

    assert stats["labelled"] == comb(n, 7)
    assert stats["count_pruned"] + stats["clique_roots"] == stats["min_witness_anchor_orbits"]
    print("n =", n, "distinct-block max overlap -> affine classes:", sorted(overlaps.items()))
    print("statistics:", dict(sorted(stats.items())))
    print("largest anchor pool (capacity, D, witness shifts):", largest)
    print("exact maximum for each D: 128; lower bound = all subsets of D", flush=True)
    return False

for n in (14, 21):
    if census(n):
        break
```
