```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import prod

@cache
def gl(d):
    return prod((1 << d) - (1 << i) for i in range(d))

@cache
def extensions(s, j):
    # Labelled quadratic forms on F_2^(s+j) vanishing on the first s-space.
    # (h,r,e): polar rank 2h, radical dimension r, sign e of the quotient;
    # e=0 means Q is nonzero on the radical, so the quotient has no sign.
    if j == 0:
        return {(0, s, 1): 1}
    out = Counter()
    for (h, r, e), n in extensions(s, j-1).items():
        t = n << (2*h)
        # Pairing with the new basis vector annihilates the old radical.
        out[h, r+1, e] += t
        out[h, r+1, 0] += t
        if not r:
            continue
        # A nonzero pairing on the old radical splits off a plane.
        if e:
            out[h+1, r-1, e] += 2*t*((1 << r)-1)
        else:
            out[h+1, r-1, 1] += t
            out[h+1, r-1, -1] += t
            if r > 1:
                out[h+1, r-1, 0] += 2*t*((1 << r)-2)
    assert sum(out.values()) == 1 << (s*j + j*(j+1)//2)
    return out

def compute(m):
    order = (1 << (m*m))*prod((1 << (2*i))-1 for i in range(1, m+1))
    orth = order // ((1 << (m-1))*((1 << m)+1))
    counts = []
    for s in range(m+1):
        p = Fraction(0)
        for j in range(2*m-s+1):
            # Each embeddable labelled form is one orbit of ordered
            # independent vectors, by Witt extension in the plus ambient space.
            n = sum(v for (h,r,e),v in extensions(s,j).items()
                    if h+r+(e == -1) <= m)
            mu = (-1)**j * (1 << (j*(j-1)//2))
            p += Fraction(mu*n, (gl(s)*gl(j)) << (s*j))
        count = p*orth
        assert count.denominator == 1 and count >= 0
        counts.append(int(count))
    delta = sum(Fraction(c, orth << s) for s,c in enumerate(counts))
    assert (delta*order).denominator == 1
    return delta, counts, order

bound = Fraction(89,325)
for m in range(3,17):
    d, counts, order = compute(m)
    if m == 3:
        assert d == Fraction(4321,13440), (d, counts)
    print(f"m={m} delta={d} approx={float(d):.12f} above_bound={d > bound}")
    if m <= 5 or d <= bound:
        print("  degree, |G|, derangements:", ((1 << m)-1) << (m-1), order, int(d*order))
        print("  plus-stabilizer counts by totally singular fixed-space dimension:", counts)
```
