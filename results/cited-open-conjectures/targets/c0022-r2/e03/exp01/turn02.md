```python
from fractions import Fraction
from itertools import combinations
from math import comb

def rref_bases(m, t):
    for pivots in combinations(range(m), t):
        rows = [1 << p for p in pivots]
        free = [(i, 1 << j) for i, p in enumerate(pivots)
                for j in range(p + 1, m) if j not in pivots]
        for mask in range(1 << len(free)):
            a = rows.copy()
            for h, (i, bit) in enumerate(free):
                if mask >> h & 1:
                    a[i] |= bit
            yield a

for t in (2, 3):
    m, r = 2*t + 1, 1 << t
    n, L = (1 << m) - 1, 2*r - 1
    # Bit x denotes coordinate x; zero is the punctured coordinate.
    E = [sum(1 << x for x in xs) for xs in (range(1, r+1), range(r, 2*r))]
    reps = [{e} for e in E]
    linear_flats = affine_flats = 0
    detected = [0, 0, 0]
    for rows in rref_bases(m, t):
        fibers = [0]*(1 << t)
        for x in range(n+1):
            b = sum(((x & a).bit_count() % 2) << j for j, a in enumerate(rows))
            fibers[b] |= 1 << x
        assert all(F.bit_count() == 2*r for F in fibers)
        linear_flats += 1
        w = fibers[0] ^ 1
        for j, deleted in enumerate((0, 1 << 1, (1 << 1) | (1 << 2))):
            detected[j] += (L - (w & deleted).bit_count()) % 2
        for F in fibers[1:]:
            affine_flats += 1
            for e, leaders in zip(E, reps):
                if e & F == e:
                    leaders.add(F ^ e)

    print(f"t={t}, n={n}, L={L}, minimum dual words={linear_flats}, "
          f"minimum shortened words={affine_flats}")
    for leaders in reps:
        inward = 0
        for e in leaders:
            assert e.bit_count() == r and not (inward & e)
            inward |= e
        c = inward.bit_count()
        print("radius, number of minimum representatives, (c,a,b):",
              r, len(leaders), (c, 0, n-c))
    for j, h in enumerate(detected):
        f = Fraction(h, linear_flats)
        print("distance, Fourier deficit, pointwise score:",
              L-j, f, (L-j)**2 * Fraction(L, n) / f)
    ball = sum(comb(n, j) for j in range(L+1))
    order = 1 << ((n+1)//2)
    print("radius-L Hamming ball bound, quotient order, forces d>L:",
          ball, order, ball < order)
```
