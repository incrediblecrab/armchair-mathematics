```python
from collections import Counter
from itertools import product
from math import comb

def singer(p, a, r):
    q = p**a
    m = a * (2*r + 1)
    N = p**m - 1
    n = N // (q - 1)
    one = (1,) + (0,) * (m-1)
    for f in product(range(p), repeat=m):
        if not f[0]:
            continue
        v, powers = one, []
        while True:
            powers.append(v)
            v = tuple(((v[j-1] if j else 0) - v[-1]*f[j]) % p
                      for j in range(m))
            if v == one:
                break
        if len(powers) == N:
            break
    else:
        raise AssertionError("no primitive polynomial")

    D = []
    for i in range(n):
        conjugates = [powers[(i * q**j) % N] for j in range(2*r+1)]
        if all(sum(coords) % p == 0 for coords in zip(*conjugates)):
            D.append(i)
    assert len(D) == (q**(2*r) - 1) // (q-1)
    return n, D, f + (1,)

def audit(p, a, r):
    q = p**a
    n, D, polynomial = singer(p, a, r)
    d = len(D)
    # Bit t is set iff point x belongs to D+t.
    at = [sum(1 << ((x-y) % n) for y in D) for x in range(n)]
    states = {(1 << n) - 1: 1}
    bad = [0]
    for k in range(1, 2*r+1):
        nxt = Counter()
        for mask, count in states.items():
            for point_mask in at:
                nxt[mask & point_mask] += count
            # Remove choices of a point already in the (k-1)-set.
            nxt[mask] -= (k-1) * count
        # Each k-set is now counted once for each choice of its last point.
        assert all(v >= 0 and v % k == 0 for v in nxt.values())
        states = {mask: v//k for mask, v in nxt.items() if v}
        assert sum(states.values()) == comb(n, k)
        assert sum(mask.bit_count()*v for mask, v in states.items()) == n*comb(d, k)
        bad.append(states.get(0, 0))

    hist = Counter()
    for mask, count in states.items():
        hist[mask.bit_count()] += count
    # Unordered pairs of maximal holes, including self-pairs, with no witness.
    b = bad[r] + sum(bad[k] * comb(k, r) * comb(r, 2*r-k) // 2
                     for k in range(r+1, 2*r+1))
    size = sum(comb(n, k) for k in range(r+1))
    print(f"q={q} r={r} n={n} d={d} polynomial(low first)={polynomial}")
    print(f"D mask={hex(sum(1 << x for x in D))} b={b} "
          f"size={size} target={1<<d} surplus={size-(1<<d)}")
    print("covering translates -> number of distinct 2r-sets:", sorted(hist.items()))

for case in [(2,1,1), (3,1,1), (2,2,1), (2,1,2), (3,1,2), (2,1,3)]:
    audit(*case)
```
