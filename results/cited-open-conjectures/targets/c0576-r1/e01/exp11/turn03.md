```python
from fractions import Fraction
from math import factorial, prod

def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def subspaces(m):
    # A bitmask includes the zero vector. Extend U by one coset of U.
    spaces = [(1, 0)]
    for k in range(m):
        size = 1 << k
        new = []
        for U, rank in spaces:
            free = (1 << size) - 1
            while free:
                v = (free & -free).bit_length() - 1
                coset = sum(1 << (u ^ v) for u in bits(U))
                new.append((U | (coset << size), rank + 1))
                free &= ~coset
        spaces += new
    return sorted(spaces, key=lambda pair: pair[1])

def binom(z, j):
    return prod(z-i for i in range(j)) / Fraction(factorial(j))

def projection(spaces, m, h):
    H = (1 << (1 << h)) - 1
    d = m-2
    data = []
    for U, k in spaces:
        deficiency = h - ((U & H).bit_count().bit_length()-1)
        if deficiency == 1:  # Its closure also contains H.
            continue
        r = k - (deficiency == 0)
        if not r:
            continue
        e = (U ^ 1) & -(U ^ 1)
        below = [(F, mob, vals) for F, _, mob, vals in data if F & U == F]
        mob = -1-sum(z for _, z, _ in below)

        # The reciprocal boundary is the reduced union of divisors indexed by
        # nonempty flats avoiding e. On a chain stratum beta comes from its
        # smallest flat. Collect the inclusion-exclusion weights by that flat.
        weighted = []
        for F, _, vals in reversed(below):
            if F & e:
                continue
            w = 1-sum(v for G, v, _ in weighted if G & F == F)
            if w:
                weighted.append((F, w, vals))
        vals = [1]  # chi(O) on an iterated linear blowup
        for b in range(1, d+1):
            vals.append(vals[-1]+sum(w*fv[b] for _, w, fv in weighted))
        data.append((U, r, mob, vals))

    samples = data[-1][-1]
    row = samples[:]
    newton = []
    while row:
        newton.append(row[0])
        row = [v-u for u, v in zip(row, row[1:])]

    # Independent characteristic-polynomial computation from the flat lattice.
    full = [1]+[0]*(d+1)
    for _, r, mob, _ in data:
        full[r] += (-1)**r * mob
    reduced = [1]
    for v in full[1:-1]:
        reduced.append(v-reduced[-1])
    assert full[-1] == reduced[-1] and reduced == newton

    # Compare also to the proposed truncated-prefix times tail product.
    predicted = [1]
    for i in range(1, m):
        predicted = [u+v for u, v in zip(predicted+[0],
                                         [0]+[(1 << i)*a for a in predicted])]
        if i == h-1:
            predicted.pop()
    assert predicted == reduced
    signed = (-1)**d * sum(z*binom(Fraction(-1,2), j)
                            for j, z in enumerate(newton))
    print(f"q=2 m={m} h={h}: chi(b*beta), b=0..{d}: {samples}; "
          f"Newton coefficients={newton}; signed chi(-beta/2)={signed}")

for m in (5, 6):
    spaces = subspaces(m)
    for h in range(4, m):
        projection(spaces, m, h)
```
