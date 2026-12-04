```python
from functools import cache
from fractions import Fraction
from itertools import product
import numpy as np

D = 1 << 48
unit = ((1, 1),)

@cache
def isolate(path, j=-1, s=0, ranks=2):
    # Q uses neighbor counts, not orbit sizes. The optional last orbit
    # consists of the s leaves at path vertex j.
    m = len(path) + 1
    Q = np.zeros((m + bool(s), m + bool(s)), dtype=np.int64)
    for i, (forward, backward) in enumerate(path):
        Q[i, i+1], Q[i+1, i] = forward, backward
    if s:
        Q[j, m], Q[m, j] = s, 1
    hints = np.linalg.eigvalsh(np.sqrt(Q * Q.T))[::-1][:ranks]
    weights = (0,) + tuple(f*b*D*D for f, b in path)

    def above(h):
        # Leading minors of hI - D*Q, with the optional leaf orbit first.
        # All are nonzero: h/D is nonintegral and each unscaled principal
        # characteristic polynomial is monic integral.
        assert h > 0 and h % 2
        older, prev = 0, (h if s else 1)
        changes = 0
        for i, w in enumerate(weights):
            cur = h*prev - w*older
            if s and i == j:
                assert prev % h == 0
                cur -= s*D*D*(prev//h)
            assert cur
            changes += (prev < 0) != (cur < 0)
            older, prev = prev, cur
        return changes

    out = []
    for rank, hint in enumerate(hints, 1):
        p = 2*(int(hint*D)//2) + 1
        while above(p) < rank:
            p -= 2
        while above(p+2) >= rank:
            p += 2
        out.append((p, p+2))
    return tuple(out)

def gap(roots):
    (l1, u1), (l2, u2) = roots
    return l1-u2, u1-l2

def broom(a, b):
    return isolate(((1, b),) + unit*(a-1), ranks=1)[0]

rows = []
by_order = {}
for n in range(31, 38):
    comets = []
    for c in range((n-2)//2 + 1):
        ell = n - 2*c
        path = ((1, c),) + unit*(ell-1) + ((c, 1),) if c else unit*(n-1)
        roots = isolate(path)
        comets.append((gap(roots), c, roots))
    comets.sort(key=lambda v: v[0][1])
    (L, U), c, croots = comets[0]
    otherL = min(v[0][0] for v in comets[1:])
    assert 0 < L < U < otherL
    feasible = equal = retained = 0
    local = []
    for a, b, k, s in product(range(2, 7), range(3, 9), range(4, 11), range(4)):
        t = n - 1 - 2*(a+b) - k - s
        if t < 3:
            continue
        feasible += 1
        B, T = broom(a, b), broom(t, k)
        if (a, b) == (t, k):
            equal += 1
            continue
        if T[1] <= B[0]:
            continue
        assert B[1] <= T[0], ("unresolved branch comparison", n, a, b, t, k, s)
        path = ((1, b),) + unit*(a-1) + ((1, 2),) + unit*t + ((k, 1),)
        roots = isolate(path, a+1, s)
        assert roots[1][0] >= B[1]  # independent direct check of sector test
        retained += 1
        lo, hi = gap(roots)
        row = (Fraction(lo, U), Fraction(hi, L), (n, a, b, t, k, s),
               (lo, hi), roots, B, T)
        local.append(row)
        rows.append(row)
    best = min(local, key=lambda v: v[1])
    by_order[n] = (c, (L, U), croots, otherL)
    print("order/feasible/equal/retained", (n, feasible, equal, retained),
          "optimal comet k, Dgap", c, (L, U),
          "best retained tuple, ratio interval", best[2], (str(best[0]), str(best[1])))

winner = min(rows, key=lambda v: v[1])
other = min((v for v in rows if v is not winner), key=lambda v: v[0])
print("D", D, "retained total", len(rows))
print("winner: ratio endpoints, (n,a,b,t,k,s), Dgap, D-symmetric roots, D-rB, D-rD")
print(winner)
print("same-order comet: k, Dgap, D-roots, minimum other comet Dgap lower bound")
print(by_order[winner[2][0]])
print("smallest competing ratio lower bound, tuple:", other[0], other[2])
print("unique certified winner:", winner[1] < other[0],
      "all retained lose:", min(v[0] for v in rows) > 1)
```
