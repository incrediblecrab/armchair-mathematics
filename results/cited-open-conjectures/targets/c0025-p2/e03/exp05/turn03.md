```python
from collections import Counter
from fractions import Fraction
from itertools import batched, product
from math import gcd, prod
import numpy as np

def verify(n, q, whole_group, expected):
    d = 2*n
    X = np.array(list(product(range(q), repeat=d)))
    unit = q**np.arange(d-1, -1, -1)
    ids = np.arange(len(X))
    r = np.arange(q)
    if q == 4:
        plus = r[:, None] ^ r
        mul = np.array([[0,0,0,0], [0,1,2,3], [0,2,3,1], [0,3,1,2]])
        neg = r
    else:
        plus, mul, neg = (r[:, None]+r) % q, (r[:, None]*r) % q, (-r) % q
    add = plus[X[:, None, :], X[None, :, :]] @ unit
    scale = mul[r[:, None, None], X] @ unit
    B = np.zeros((len(X), len(X)), dtype=int)
    for i in range(n):
        pos = mul[X[:, i, None], X[None, :, n+i]]
        sub = mul[X[:, n+i, None], X[None, :, i]]
        B = plus[B, plus[pos, neg[sub]]]

    lines = sorted(set(scale[1:, 1:].min(axis=0)))
    planes = {}
    for j, v in enumerate(lines):
        for w in lines[:j]:
            if B[v, w] == 0:
                span = add[scale[:, v, None], scale[:, w]]
                planes.setdefault(tuple(sorted(span.flat)), (v, w))
    m = len(planes)
    src = np.array(list(planes.values()))
    member = np.zeros((m, len(X)), dtype=bool)
    for i, p in enumerate(planes):
        member[i, list(p)] = True
    in_W = np.all(X[:, 2:] == 0, axis=1)

    # A complete column tuple has the standard nonsingular Gram matrix,
    # hence is automatically a basis. For a stabilizer, require g(e1),g(e2) in W.
    def matrices(cols=()):
        j = len(cols)
        if j == d:
            yield cols
            return
        ok = ids != 0
        if not whole_group and j < 2:
            ok &= in_W
        for i, col in enumerate(cols):
            ok &= B[col] == B[unit[i], unit[j]]
        for col in ids[ok]:
            yield from matrices(cols + (col,))

    hist = Counter()
    for batch in batched(matrices(), 128):
        C = np.array(batch)
        im = np.zeros((len(C), m, 2), dtype=int)
        for j in range(d):
            im = add[im, scale[X[src, j], C[:, j, None, None]]]
        fixed = member[np.arange(m)[None, :, None], im].all(axis=2).sum(axis=1)
        hist.update(map(int, fixed))

    sp = q**(n*n) * prod(q**(2*i)-1 for i in range(1, n+1))
    total = sum(hist.values())
    if whole_group:
        assert total == sp
        delta = Fraction(hist[0], total)
    else:
        assert total*m == sp and hist[0] == 0
        delta = 1 - sum(Fraction(v, k) for k, v in hist.items()) / total
    assert delta == expected
    order = sp // gcd(2, q-1)
    print(f"(n,q)=({n},{q}), degree={m}, enumerated={total}, "
          f"PSp derangements={delta*order}/{order}, delta={delta}", flush=True)
    if whole_group:
        print("Sp fixed-plane histogram (fixed planes: elements):",
              sorted(hist.items()), flush=True)

verify(2, 3, True, Fraction(31, 80))
verify(3, 2, False, Fraction(143, 315))
verify(2, 4, False, Fraction(219, 425))
```
