```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
from time import monotonic

def catalan(k):
    return comb(2*k, k) // (k+1)

def experiment(n, step):
    chords = [(i, j) for i in range(n) for j in range(i+2, n) if j-i < n-1]
    bit = {e: 1 << k for k, e in enumerate(chords)}

    @cache
    def triangulate(i, j):
        if j-i <= 1:
            return (0,)
        return tuple(a | b | bit.get((i, k), 0) | bit.get((k, j), 0)
                     for k in range(i+1, j)
                     for a in triangulate(i, k) for b in triangulate(k, j))

    tri = set(triangulate(0, n-1))
    assert len(tri) == catalan(n-2)
    assert all(t.bit_count() == n-3 for t in tri)
    for (a, b), (c, d) in combinations(chords, 2):
        if a < c < b < d or c < a < d < b:
            assert not any(t & bit[a,b] and t & bit[c,d] for t in tri)

    def ear(i):
        return bit[tuple(sorted(((i-1) % n, (i+1) % n)))]

    star = catalan(n-3)
    assert all(sum(bool(t & ear(i)) for t in tri) == star for i in range(n))
    images = [bit[tuple(sorted(((i+step) % n, (j+step) % n)))] for i,j in chords]

    def rotate(t):
        return sum(images[k] for k in range(len(chords)) if t >> k & 1)

    unseen = tri.copy()
    kept = []
    sizes = Counter()
    while unseen:
        t = min(unseen)
        orbit = [t]
        u = rotate(t)
        while u != t:
            assert u in unseen and u not in orbit
            orbit.append(u)
            u = rotate(u)
        unseen.difference_update(orbit)
        sizes[len(orbit)] += 1
        if all(a & b for a,b in combinations(orbit, 2)):
            kept.append(tuple(sorted(orbit)))
    kept.sort()
    m = len(kept)
    raw = [0]*m
    for i, j in combinations(range(m), 2):
        if all(a & b for a in kept[i] for b in kept[j]):
            raw[i] |= 1 << j
            raw[j] |= 1 << i

    perm = sorted(range(m), key=lambda i: (-raw[i].bit_count(), kept[i][0]))
    orbits = [kept[i] for i in perm]
    w = list(map(len, orbits))
    adj = [sum(1 << j for j,h in enumerate(perm) if raw[i] >> h & 1) for i in perm]
    full = (1 << m)-1
    print(f"\n(n,step)=({n},{step}) triangulations={len(tri)} star={star}"
          f" all_orbits_by_size={dict(sorted(sizes.items()))}"
          f" kept_by_size={dict(sorted(Counter(w).items()))}"
          f" edges={sum(x.bit_count() for x in adj)//2}", flush=True)

    def vertices(mask):
        while mask:
            b = mask & -mask
            yield b.bit_length()-1
            mask ^= b

    def verify(mask):
        family = [t for i in vertices(mask) for t in orbits[i]]
        assert len(set(family)) == len(family) == sum(w[i] for i in vertices(mask))
        assert set(map(rotate, family)) == set(family)
        assert all(a & b for a,b in combinations(family, 2))
        return len(family)

    if n == 8:
        designated, need, benchmark = bit[0,4], 1, 25
    elif n == 9:
        designated, need, benchmark = sum(ear(i) for i in (0,3,6)), 2, 98
    else:
        designated, need, benchmark = sum(ear(i) for i in range(0,n,2)), 3, 240
    best = sum(1 << i for i,o in enumerate(orbits)
               if (o[0] & designated).bit_count() >= need)
    best_w = verify(best)
    assert best_w == benchmark == sum((t & designated).bit_count() >= need for t in tri)

    for i in range(m):
        p, q, weight = adj[i], 1 << i, w[i]
        while p:
            b = p & -p
            j = b.bit_length()-1
            q |= b
            weight += w[j]
            p &= adj[j]
        if weight > best_w:
            best, best_w = q, weight

    def coloring(p):
        # Each color is independent. A clique takes at most its heaviest vertex.
        seq, bounds, cap = [], [], 0
        while p:
            available, heaviest = p, 0
            while available:
                b = available & -available
                i = b.bit_length()-1
                p ^= b
                available = (available ^ b) & ~adj[i]
                heaviest = max(heaviest, w[i])
                seq.append(i)
                bounds.append(cap + heaviest)
            cap += heaviest
        return seq, bounds

    root_bound = coloring(full)[1][-1]
    print(f"benchmark={benchmark} greedy_lower={best_w} root_coloring_upper={root_bound}",
          flush=True)

    def search(decision, seconds):
        nonlocal best, best_w
        nodes = 0
        deadline = monotonic() + seconds

        def visit(p, q, weight):
            nonlocal best, best_w, nodes
            nodes += 1
            if nodes % 1024 == 0 and monotonic() >= deadline:
                raise TimeoutError
            if weight > best_w:
                best, best_w = q, weight
            if decision and best_w > star:
                return True
            seq, bounds = coloring(p)
            for i, bound in zip(reversed(seq), reversed(bounds)):
                threshold = max(star, best_w) if decision else best_w
                if weight + bound <= threshold:
                    break
                if visit(p & adj[i], q | (1 << i), weight + w[i]):
                    return True
                p ^= 1 << i
            return False

        try:
            found = visit(full, 0, 0)
            return ("WITNESS" if found else "EXHAUSTED"), nodes
        except TimeoutError:
            return "TIME_LIMIT", nodes

    status, nodes = search(True, 35)
    print(f"threshold_search={status} nodes={nodes}", flush=True)
    opt = None
    if best_w <= star:
        opt, nodes = search(False, 48)
        print(f"optimization={opt} nodes={nodes}", flush=True)
    assert verify(best) == best_w
    lex_mask = sum(1 << perm[i] for i in vertices(best))
    print("verified_size=", best_w, "selected_orbits_by_size=",
          dict(sorted(Counter(w[i] for i in vertices(best)).items())),
          "selected_kept_orbits_bitset_in_increasing_rep_order=", hex(lex_mask),
          "exact_optimum=", best_w if opt == "EXHAUSTED" else None, flush=True)
    if best_w > star:
        print("COUNTEREXAMPLE: rotate each of these representative chord masks by",
              step, "mod", n, "; bit 0 is the first lexicographic internal chord:")
        print([hex(t) for t in sorted(orbits[i][0] for i in vertices(best))], flush=True)

for case in [(8,4), (9,3), (10,2)]:
    experiment(*case)
```
