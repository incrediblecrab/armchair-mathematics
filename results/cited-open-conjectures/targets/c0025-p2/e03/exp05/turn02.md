```python
from collections import Counter
from fractions import Fraction as F
from math import gcd, prod
import numpy as np

def count_from_planes(n, q):
    d = 2*n
    ids = np.arange(q**d)
    basis = q**np.arange(d)
    coords = (ids[:, None] // basis) % q
    x = np.arange(q)
    if q == 4:  # F_2[a]/(a^2+a+1), with a encoded as 2
        plus = x[:, None] ^ x
        times = np.array([[0,0,0,0], [0,1,2,3], [0,2,3,1], [0,3,1,2]])
        neg = x
    else:
        plus, times, neg = (x[:, None]+x) % q, (x[:, None]*x) % q, (-x) % q
    add = plus[coords[:, None, :], coords[None, :, :]] @ basis
    scale = times[x[:, None, None], coords] @ basis
    gram = np.zeros((len(ids), len(ids)), dtype=int)
    for i in range(n):
        pos = times[coords[:, i, None], coords[None, :, n+i]]
        sub = times[coords[:, n+i, None], coords[None, :, i]]
        gram = plus[gram, plus[pos, neg[sub]]]

    lines = sorted({min(scale[1:, v]) for v in ids[1:]})
    planes = {}
    for i, v in enumerate(lines):
        for w in lines[:i]:
            if gram[v, w] == 0:
                span = add[scale[:, v][:, None], scale[:, w]]
                planes.setdefault(tuple(sorted(span.ravel())), (v, w))
    u, v = np.array(list(planes.values())).T
    rows = np.arange(len(planes))
    member = np.zeros((len(planes), len(ids)), dtype=bool)
    for i, plane in enumerate(planes):
        member[i, list(plane)] = True

    # Enumerate ordered symplectic bases whose first two vectors span W=<e1,e2>.
    # These are precisely the matrices in its stabilizer H in Sp.
    hist = Counter()
    def visit(cols, span):
        j = len(cols)
        if j == d:
            image = np.zeros_like(ids)
            for i, col in enumerate(cols):
                image = add[image, scale[coords[:, i], col]]
            k = int(np.count_nonzero(member[rows, image[u]] & member[rows, image[v]]))
            assert k > 0
            hist[k] += 1
            return
        ok = (ids < q*q) if j < 2 else np.ones(len(ids), dtype=bool)
        ok[span] = False
        for i, col in enumerate(cols):
            ok &= (gram[col] == gram[basis[i], basis[j]])
        for col in ids[ok]:
            visit(cols + [col], add[span[:, None], scale[:, col]].ravel())
    visit([], np.array([0]))

    h = sum(hist.values())
    sp = q**(n*n) * prod(q**(2*i)-1 for i in range(1, n+1))
    assert h * len(planes) == sp
    # Double-count incidences (g, fixed plane), weighting each by 1/fix(g).
    delta = 1 - sum(F(count, k) for k, count in hist.items()) / h
    order = sp // gcd(2, q-1)
    print(f"(n,q)=({n},{q}): planes={len(planes)}, |H in Sp|={h}, "
          f"PSp derangements={delta*order}/{order}, delta={delta}")
    return delta

for n, q, expected in [(3, 2, F(143,315)), (2, 4, F(219,425)), (2, 3, F(31,80))]:
    assert count_from_planes(n, q) == expected
```
