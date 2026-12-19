```python
import numpy as np
from collections import Counter

def scan(q):
    f = np.arange(q)
    if q == 3:
        add = (f[:, None] + f) % 3
        mul = (f[:, None] * f) % 3
        neg, inv = (-f) % 3, np.array([0, 1, 2])
    else:
        # F4 = F2[w]/(w^2+w+1), with 2=w and 3=w+1.
        add = f[:, None] ^ f
        mul = np.array([[0,0,0,0], [0,1,2,3], [0,2,3,1], [0,3,1,2]])
        neg, inv = f, np.array([0, 1, 3, 2])

    def mm(a, b):
        p = [mul[a[..., :, i, None], b[..., None, i, :]] for i in range(3)]
        return add[add[p[0], p[1]], p[2]]

    def tr(a):
        return a.swapaxes(-1, -2)

    def cross(x, y):
        j, k = [1,2,0], [2,0,1]
        return add[mul[x[..., j], y[..., k]], neg[mul[x[..., k], y[..., j]]]]

    def det(a):
        terms = mul[a[..., 0, :], cross(a[..., 1, :], a[..., 2, :])]
        return add[add[terms[..., 0], terms[..., 1]], terms[..., 2]]

    def invT(a):
        cofactor = np.stack([cross(a[(i+1)%3], a[(i+2)%3]) for i in range(3)])
        return mul[inv[det(a)], cofactor]

    weights = q ** np.arange(8, -1, -1)

    def decode(ids):
        return ((ids[..., None] // weights) % q).reshape(ids.shape + (3,3))

    def key(a):
        x = a.reshape(a.shape[:-2] + (9,))
        pivot = np.take_along_axis(x, (x != 0).argmax(-1)[..., None], axis=-1)
        assert np.all(pivot != 0)
        return mul[inv[pivot], x] @ weights

    def show(a):
        return "/".join("".join(map(str, row)) for row in a.tolist())

    raw = decode(np.arange(q**9))
    flat = raw.reshape(-1, 9)
    first = flat[np.arange(len(raw)), (flat != 0).argmax(1)]
    G = raw[(first == 1) & (det(raw) != 0)]
    del raw, flat
    d = det(G)
    # One determinant-one lift per element of PSL, acting on all of PGL.
    T = mul[d[:, None, None], G] if q == 3 else G[d == 1]
    assert (len(G), len(T)) == {3: (5616, 5616), 4: (60480, 20160)}[q]
    assert np.all(det(T) == 1)
    ids = key(G)
    remaining = np.zeros(q**9, dtype=bool)
    remaining[ids] = True
    I = np.eye(3, dtype=int)
    identity = key(I)
    orders = Counter()
    survivors = []

    print(f"q={q}: |PGL|={len(G)}, |PSL|={len(T)}")
    print("order  |C|  |row image|  preimages of A  A  t (tAt^T ~ A^T)")
    for A, a in zip(G, ids):
        if not remaining[a]:
            continue
        images = key(mm(mm(T, A), tr(T)))
        C = np.unique(images)
        assert np.all(remaining[C]) and len(T) % len(C) == 0
        remaining[C] = False

        H = invT(A)
        assert np.array_equal(mm(tr(A), H), I)
        square = mm(A, H)  # (A tau)^2
        power = I
        for m in range(1, len(T) + 1):
            power = mm(power, square)
            if key(power) == identity:
                break
        else:
            raise AssertionError("Projective order not found")
        order = 2*m
        orders[order] += 1
        if order == 2:
            continue

        B = decode(C)
        row = key(mm(mm(B, H), tr(B)))
        assert np.all(np.isin(row, C))
        nout = len(np.unique(row))
        if nout == len(C):
            survivors.append(show(A))

        at = key(tr(A))
        witness = np.flatnonzero(images == at)
        assert len(witness) and a != at
        i, j = np.searchsorted(C, [a, at])
        assert C[i] == a and C[j] == at and row[i] == row[j] == a
        print(order, len(C), nout, np.count_nonzero(row == a),
              show(A), show(T[witness[0]]), flush=True)

    assert not remaining.any()
    print("class counts by order:", sorted(orders.items()))
    print("composite-order latin survivors:", survivors, flush=True)

for q in (3, 4):
    scan(q)
```
