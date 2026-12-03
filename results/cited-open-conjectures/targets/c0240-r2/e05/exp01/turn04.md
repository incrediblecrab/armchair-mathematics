```python
from itertools import combinations

n = 31
ALL = (1 << n) - 1
remaining = [692601426, 676508986, 642489126, 1007156743, 1430961495,
             1826338662, 2035635583, 1457519467, 2128474998, 1600124414,
             1876361083, 2144857974]

def rot(m, s):
    s %= n
    return ((m << s) & ALL) | (m >> (n - s))

def points(m):
    while m:
        bit = m & -m
        yield bit.bit_length() - 1
        m ^= bit

def mul(m, u):
    return sum(1 << ((u * x) % n) for x in points(m))

def star_weights(C):
    # Count W(H) for H contained in C. For any mask containing shift 0,
    # this is its global multiplicity, not merely a lower bound.
    negC = mul(C, -1)
    weights = {ALL: 1}
    for x in points(C):
        wx = rot(negC, x)
        new = weights.copy()
        for m, k in weights.items():
            q = m & wx
            new[q] = new.get(q, 0) + k
        weights = new
    assert all(m & 1 for m in weights)
    assert sum(weights.values()) == 1 << C.bit_count()
    return weights

def anchor_rep(R, stabilizer):
    best = ALL
    for u in stabilizer:
        m = mul(R, u)
        best = min(best, *(rot(m, -x) for x in points(m)))
    return best

print("C c eligible_star_weight realized_anchor_orbits live_orbits "
      "max_anchor_weight target", flush=True)
for C in remaining:
    c = C.bit_count()
    w = star_weights(C)
    eligible = sum(k for m, k in w.items() if m.bit_count() >= 3)
    win = [rot(C, i) for i in range(n)]
    # Eligible holes in star 0 and star d: exclude just the exact 2-mask.
    pair = [eligible] + [(1 << (C & win[d]).bit_count()) -
                          w.get(1 | (1 << d), 0) for d in range(1, n)]
    assert all(pair[d] == pair[-d] for d in range(1, n))
    assert eligible == (1 << c) - w.get(1, 0) - sum(
        w.get(1 | (1 << d), 0) for d in range(1, n))
    stabilizer = [u for u in range(1, n) if mul(C, u) == C]
    anchors = {anchor_rep(m, stabilizer) for m in w if m.bit_count() == 3}
    live = []
    high = 0
    for R in sorted(anchors):
        i, j, k = points(R)
        assert i == 0 and w[R] > 0
        # Exact weight of all eligible masks intersecting R, by
        # inclusion-exclusion on its three stars. Triple membership
        # already implies eligibility.
        weight = (3 * eligible - pair[j] - pair[k] - pair[k-j] +
                  (1 << (C & win[j] & win[k]).bit_count()))
        high = max(high, weight)
        if weight > (1 << c):
            live.append((R, weight))
    print(C, c, eligible, len(anchors), len(live), high, 1 << c, flush=True)
    if live:
        print("  tightest and loosest live (R_mask, weight):",
              min(live, key=lambda a: a[1]), max(live, key=lambda a: a[1]),
              flush=True)
```
