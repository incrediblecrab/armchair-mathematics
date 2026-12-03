```python
from collections import Counter
from itertools import combinations, product
from math import gcd

def singer7():
    p, v = 7, 57
    for A, B, C in product(range(1, p), range(p), range(p)):
        if any((x**3 - C*x*x - B*x - A) % p == 0 for x in range(p)):
            continue
        a, b, c = 1, 0, 0
        L = []
        for i in range(v):
            if c == 0:
                L.append(i)
            a, b, c = A*c % p, (a+B*c) % p, (b+C*c) % p
            if b == c == 0:
                break
        if i+1 == v:
            return L
    raise AssertionError("no Singer cycle")

def affine_key(D, v):
    return min(tuple(sorted(u*(x-a) % v for x in D))
               for u in range(1, v) if gcd(u, v) == 1 for a in D)

def rotate(m, i, v):
    return ((m << i) | (m >> (v-i))) & ((1 << v)-1)

def placements(D, v):
    m = sum(1 << x for x in D)
    T = [rotate(m, i, v) for i in range(v)]
    assert len(set(T)) == v
    holes = {}
    for i, j in combinations(range(v), 2):
        cap = T[i] & T[j]
        pair = (1 << i) | (1 << j)
        h = cap
        while True:
            holes[h] = holes.get(h, 0) | pair
            if h == 0:
                break
            h = (h-1) & cap
    W = Counter(holes.values())
    assert all(p.bit_count() >= 2 for p in W)
    return W

def upper_bounds(W, v, target):
    # Every nonempty clique has a class P of minimum placement cardinality.
    # Rotate P to an orbit representative; all other classes lie in its list.
    seen = set()
    largest_raw = largest_bound = 0
    unresolved = []
    for p in sorted(W):
        if p in seen:
            continue
        orbit = {rotate(p, i, v) for i in range(v)}
        assert all(W.get(s) == W[p] for s in orbit)
        seen.update(orbit)
        k = p.bit_count()
        choices = [s for s in W if s & p and s.bit_count() >= k]
        raw = sum(W[s] for s in choices)
        largest_raw = max(largest_raw, raw)
        bound = raw
        if bound > target:
            # Within a color the placement masks are pairwise disjoint, so
            # their contribution to a clique is at most the largest weight.
            colors = []
            for s in sorted(choices, key=lambda s: (-W[s], -s.bit_count(), s)):
                for j, (used, cost) in enumerate(colors):
                    if not s & used:
                        colors[j] = (used | s, cost)
                        break
                else:
                    colors.append((s, W[s]))
            bound = sum(cost for used, cost in colors)
        largest_bound = max(largest_bound, bound)
        if bound > target:
            unresolved.append((p, k, len(choices), bound))
    return largest_raw, largest_bound, unresolved

lines = {3: [0,1,3,9], 4: [0,1,4,14,16], 5: [0,1,3,8,12,18], 7: singer7()}
for q, L in lines.items():
    v = q*q+q+1
    assert len(L) == q+1
    assert Counter((a-b) % v for a in L for b in L if a != b) == Counter(range(1, v))
    groups = {}
    for d in range(1, v):
        D = set(L) | {(x+d) % v for x in L}
        groups.setdefault(affine_key(D, v), []).append(d)
    print("q =", q, "L =", L, "affine shift classes =", len(groups), flush=True)
    for shifts in groups.values():
        d = shifts[0]
        D = set(L) | {(x+d) % v for x in L}
        assert len(D) == 2*q+1
        target = 1 << len(D)
        W = placements(D, v)
        raw, bound, unresolved = upper_bounds(W, v, target)
        print("d =", d, "orbit size =", len(shifts),
              "multi holes =", sum(W.values()), "classes =", len(W),
              "raw UB =", raw, "certified UB =", bound, "canonical =", target,
              "unresolved pivots =", unresolved, flush=True)
```
