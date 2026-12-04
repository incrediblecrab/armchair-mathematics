```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb

@cache
def ribbon(w):
    # Ribbon determinant recurrence: append the last row, then subtract
    # the term merging it with the preceding row. Multiply by h_d via Pieri.
    if len(w) == 1:
        return {(w[0], 0, 0): 1}
    d = w[-1]
    out = Counter()
    for (a, b, c), n in ribbon(w[:-1]).items():
        for z in range(min(d, b - c) + 1):
            for y in range(min(d - z, a - b) + 1):
                out[a + d - y - z, b + y, c + z] += n
    out.subtract(ribbon(w[:-2] + (w[-2] + d,)))
    assert all(n >= 0 for n in out.values())
    return +out

def lr(w, mu, M):
    # Independent bottom-to-top enumeration. a,b,c count letters in
    # the unfilled prefix, INCLUDING the current row.
    D = [M * v for v in w]
    r = len(D)
    caps, pref = [], [(0, 0, 0)]
    for i, d in enumerate(D):
        cx = d if i == 0 else d - M        # no 1 in the right overlap
        cy = 0 if i == 0 else d
        cz = 0 if i < 2 else d if i == r - 1 else d - M
        caps.append((cx, cy, cz))
        pref.append(tuple(p + q for p, q in zip(pref[-1], caps[-1])))

    @cache
    def visit(i, a, b, c, t):
        if i == 0:
            return int((a, b, c) == (D[0], 0, 0))
        d = D[i]
        X, Y, Z = pref[i]
        cx, cy, cz = caps[i]
        # The lower row ends in (M-t) twos and t threes in the overlap.
        # The current row must start with at least M-t ones and its
        # first M entries cannot contain threes (already enforced by cz).
        xlo = max(0, a - X, M - t)
        ylo, zlo = max(0, b - Y), max(0, c - Z)
        # Row word 3^z 2^y 1^x: ballot iff a-x >= b and b-y >= c,
        # given that the earlier prefix is itself ballot.
        xhi = min(cx, a - b, a - D[0])
        yhi, zhi = min(cy, b - c), min(cz, c)
        n = 0
        for x in range(max(xlo, d - yhi - zhi), min(xhi, d - ylo - zlo) + 1):
            for y in range(max(ylo, d - x - zhi), min(yhi, d - x - zlo) + 1):
                z = d - x - y
                n += visit(i - 1, a - x, b - y, c - z, min(M, z))
        return n

    ans = visit(r - 1, *(M * v for v in mu), M)
    visit.cache_clear()
    return ans

# The paper cites polynomiality of each stretching function. Its degree
# is at most 2r-5 here: row 1 is fixed, row 2 has one free count, rows
# 3 through r-1 have two each, and content fixes row r. Each free count
# is in [0,4M], so the function is O(M^(2r-5)). Thus 2r-4 distinct
# positive scales certify an identity of polynomials, not just a trend.
for r in (4, 5, 6):
    scales = range(1, 2*r - 3)
    linear = tuple(2*M + 1 for M in scales)
    quadratic = tuple(comb(M + 2, 2) for M in scales)
    hist = Counter()
    for w in product((2, 3, 4), repeat=r):
        for mu, n in ribbon(w).items():
            if mu[2] == 0 or n != 3:
                continue
            counts = tuple(lr(w, mu, M) for M in scales)
            assert counts[0] == 3, (w, mu, counts)
            if counts not in (linear, quadratic):
                lam = tuple(sum(v - 1 for v in w[i+1:]) for i in range(r))
                nu = tuple(v + d for v, d in zip(lam, w))
                print("ANOMALY: w, lambda, mu, nu, counts", w, lam, mu, nu,
                      counts, flush=True)
            hist[counts] += 1
            if r == 6:
                print("six-row hit:", w, mu, counts, flush=True)
    print("r, degree bound, hits, profiles:", r, 2*r - 5, sum(hist.values()),
          dict(hist), flush=True)
```
