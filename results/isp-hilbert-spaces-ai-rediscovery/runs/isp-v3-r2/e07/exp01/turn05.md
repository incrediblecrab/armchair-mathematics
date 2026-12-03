```python
from fractions import Fraction as F

# Column r maps to column-basis vector e_(r+1) times w(r).
# The last column of each finite section is zero.
def w(r):
    t = 0
    while r % 3 == 2:
        t += 1
        r //= 3
    return F(1 if r % 3 == 0 else -1, 2 ** (3 ** t))

def check(m, s):
    d, L = 3**m, 3**s
    N = d * L
    # Embed C^d as L repeated blocks divided by sqrt(L).
    # Distinct old columns still have disjoint image supports. Thus the
    # compression is a weighted cyclic shift, and the leakage Gram is diagonal.
    sums = [F(0) for _ in range(d)]
    squares = sums.copy()
    for r in range(N - 1):
        a = w(r)
        sums[r % d] += a
        squares[r % d] += a*a
    means = [v/L for v in sums]
    assert means == [w(i) for i in range(d-1)] + [0]
    gram = [v/L - a*a for v, a in zip(squares, means)]
    leak2 = sum(F(2, 3**(t+1)) * F(1, 2**(2*3**(m+t))) for t in range(s))
    assert gram == [0]*(d-1) + [leak2]
    assert 0 < leak2 < F(1, 2**(2*3**m))

    # Every invariant cut is a coordinate tail (single weighted Jordan
    # block). Exhaust ALL cuts. Take old h=e_0 and x=e_(d-1); they are
    # separated perfectly at the old level. Demand squared pin >= 1/2.
    lost_h = lost_x = 0
    best = None
    for k in range(N + 1):
        if 2*lost_h >= L:
            val = F(lost_x, L)
            if best is None or val < best:
                best = val
        lost_h += (k % d == 0)
        lost_x += (k % d == d-1)
    assert best == F(L-1, 2*L)
    return best

for m in range(1, 5):
    print("old dimension", 3**m, "squared leakage <", F(1, 2**(2*3**m)),
          "minimum squared extension costs", [str(check(m,s)) for s in range(1,5)])
```
