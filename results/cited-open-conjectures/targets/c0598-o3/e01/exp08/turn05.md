```python
from itertools import product
from collections import Counter

H = (1, 2, 4, 8)
T = tuple(s for s in range(1, 16) if s.bit_count() <= 2)

def closed(x, y):
    """Return a Boolean constant or the exact mask key for y in N[x]."""
    if x == y:
        return True
    s, a, b = x
    t, c, d = y
    if a < 0 or c < 0:
        return (a < 0 and c < 0) or bool(s & t)
    return (*sorted((s.bit_count(), t.bit_count())),
            (s & t).bit_count(), int(a == c), int(b == d))

totals = Counter()
for A, B in product(range(1, 7), repeat=2):
    hubs = [(s, -1, -1) for s in H]
    V = hubs + list(product(T, range(A), range(B)))
    immediate = delayed = comparisons = 0
    for r in V:
        if any(closed(h, r) is True for h in hubs[:3]):
            immediate += 1
            continue
        s, a, b = r
        assert s == 8
        delayed += 1
        e = (1, a, b)
        # From hubs 1,2,4 respectively, move to e,1,8.
        dest = (e, hubs[0], hubs[3])
        assert all(closed(h, x) is True for h, x in zip(hubs, dest))
        multiplicities = Counter()
        for q in V:
            if any(closed(h, q) is True for h in dest[1:]):
                continue
            # Outside the two hub neighborhoods, every possible robber
            # move is covered by e under the very same mask bit.
            rq, eq = closed(r, q), closed(e, q)
            assert isinstance(rq, tuple) and rq == eq, (A, B, r, q, rq, eq)
            multiplicities[rq] += 1
            comparisons += 1
        assert sum(multiplicities.values()) == 3*A*B
        if (A, B, a, b) == (6, 6, 0, 0):
            print("6x6 residual response keys and multiplicities:", sorted(multiplicities.items()))
    assert (immediate, delayed, comparisons) == (4+9*A*B, A*B, 3*(A*B)**2)
    totals.update(grids=1, first_turn=immediate, second_turn_bound=delayed,
                  identical_mask_key_checks=comparisons)
    if (A, B) == (6, 6):
        print("6x6:", len(V), "starts;", immediate, "immediate;", delayed,
              "others covered by the explicit move;", comparisons, "residual comparisons")
print("All ordered grid sizes:", dict(totals))
```
