```python
from functools import cache
from itertools import product
from math import comb, prod

def test(p, n):
    q = p**n
    D = q // p
    m = q - D + 4
    caps = (q-1, D-1, q-1, q-1, q-1, q-1, q-1, q-1, m)
    profile = (2*D, 0, q-p, q-D+p, q-D, 0, q-D, 0, D)
    points = ((0,0,0,0), (0,0,0,1), (1,0,0,0), (1,0,0,D),
              (0,1,0,0), (0,1,0,D), (0,0,1,0), (0,0,1,D), (1,1,1,0))
    ordinary = tuple(sum(c*g[j] for c, g in zip(profile, points)) for j in range(4))
    assert sum(caps) == 8*q-4 and sum(profile) == 4*q
    assert all(0 <= c <= a for c, a in zip(profile, caps))
    assert ordinary == (2*q, q, q, D*(q-D+p)) and all(x % q == 0 for x in ordinary)
    witness = prod(comb(a, c) for a, c in zip(caps, profile))

    # For a fixed pair total, count every indexed selection by its height residue.
    @cache
    def weights(total, upper_cap, height):
        w = {}
        for b in range(max(0, total-(q-1)), min(total, upper_cap)+1):
            r = b*height % q
            w[r] = w.get(r, 0) + comb(upper_cap, b)*comb(q-1, total-b)
        return w

    by_marks = []
    for t in range(m+1):
        # The mark contributes t to each horizontal coordinate.
        axis_totals = range((-t) % q, 2*q-1, q)
        count = 0
        for s1, s2, s3 in product(axis_totals, repeat=3):
            s0 = 4*q-t-s1-s2-s3
            if not 0 <= s0 <= q+D-2:
                continue
            origin = weights(s0, D-1, 1)
            axes = [weights(s, q-1, D).items() for s in (s1, s2, s3)]
            for (a, x), (b, y), (c, z) in product(*axes):
                count += x*y*z*origin.get((-a-b-c) % q, 0)
        by_marks.append(comb(m, t)*count)

    assert by_marks[0] == 0 and 0 < witness <= by_marks[D]
    print(f"p={p} n={n} q={q} D={D} m={m} length={sum(caps)}")
    print("profile:", profile, "ordinary sum:", ordinary)
    print("mark counts with zero coefficient:", [t for t, v in enumerate(by_marks) if v == 0])
    print("single-profile indexed contribution:", witness)
    print("full indexed coefficient:", sum(by_marks))

for p, n in ((3, 3), (3, 4), (5, 3)):
    test(p, n)
```
