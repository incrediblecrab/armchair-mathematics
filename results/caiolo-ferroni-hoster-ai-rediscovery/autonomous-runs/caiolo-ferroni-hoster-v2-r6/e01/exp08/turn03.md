```python
from itertools import accumulate

def vectors(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit

def binary_check(a, b, keep_core):
    # Bits 0-1 are C, 2-3 are U, and 4-5 are V. Binary nonzero vectors are points.
    points = set(range(1, 4)) if keep_core else set()
    for shift, count in ((2, a), (4, b)):
        points.update((direction << shift) | c
                      for direction in range(1, count + 1) for c in range(4))

    # Each flat is identified by its vector span, stored as a bitset of vectors.
    level = {1}
    spans = []
    ranks = []
    profile = []
    while level:
        r = len(profile)
        profile.append(len(level))
        ranks.extend([r] * len(level))
        spans.extend(sorted(level))
        following = set()
        for S in level:
            basis_span = tuple(vectors(S))
            for p in points:
                if not (S >> p) & 1:
                    following.add(S | sum(1 << (v ^ p) for v in basis_span))
        level = following
    assert len(profile) == 7 and spans[-1] == (1 << 64) - 1
    upper = [[j for j in range(i, len(spans)) if S & spans[j] == S]
             for i, S in enumerate(spans)]

    # Directly compute the top column of -bar((chi^rev)^sgn)^(-1).
    H = {len(spans)-1: [1]}
    for i in reversed(range(len(spans)-1)):
        chi_rev = {j: [0]*(ranks[j]-ranks[i]+1) for j in upper[i]}
        for w in upper[i]:
            mu = 1 if w == i else -sum(chi_rev[w])
            d = ranks[w] - ranks[i]
            for j in upper[w]:
                chi_rev[j][d] += mu
        out = [0]*(6-ranks[i])
        for j in upper[i][1:]:
            p = chi_rev[j]
            assert sum(p) == 0
            d = ranks[j] - ranks[i]
            # Coefficients of p/(x-1) are minus the partial sums.
            for k, partial in enumerate(accumulate(p[:-1])):
                for ell, coeff in enumerate(H[j]):
                    out[k+ell] += (-1)**(d+1)*partial*coeff
        H[i] = out

    h = H[0]
    assert h == h[::-1]
    A = h[0]
    B = h[1]-5*A
    C = h[2]-10*A-3*B
    print((a,b,keep_core), "points", len(points), "flats by rank", profile,
          "H ascending", h, "gamma", (A,B,C), "Delta", B*B-4*A*C)

binary_check(2, 2, False)
binary_check(2, 3, False)
binary_check(3, 3, True)
```
