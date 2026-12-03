```python
from math import comb
import numpy as np

P = 1_000_000_007

def walsh_rows(n):
    k = np.arange(n + 1, dtype=np.int64)
    signed = np.empty(n + 1, dtype=np.int64)
    signed[0] = t = 1
    inv = [0, 1]
    for i in range(1, n + 1):
        if i > 1:
            inv.append(P - (P // i) * inv[P % i] % P)
        t = t * (n + 1 - i) % P * inv[i] % P
        signed[i] = -t if i & 1 else t

    rows = np.empty((4, n + 1), dtype=np.int64)
    rows[0] = signed % P
    for j in range(1, 4):
        rows[j] = rows[j - 1] * (n - 2*k) % P
    W = rows.copy()
    h = 1
    while h <= n:
        blocks = W.reshape(4, -1, 2*h)
        left = blocks[:, :, :h].copy()
        right = blocks[:, :, h:].copy()
        blocks[:, :, :h] = (left + right) % P
        blocks[:, :, h:] = (left - right) % P
        h *= 2
    return rows, W

def ordinary_moments(n, a, b, u, v):
    sums = [0]*4
    t = 1
    for k in range(n + 1):
        if (a & k).bit_count() % 2 == u and (b & k).bit_count() % 2 == v:
            term = -t if k & 1 else t
            for j in range(4):
                sums[j] += term
                term *= k
        if k < n:
            t = t * (n-k) // (k+1)
    return sums

def search(m):
    N = 1 << m
    n = N - 1
    high = N // 2
    rows, W = walsh_rows(n)
    wt = np.array([k.bit_count() for k in range(N)], dtype=np.uint8)
    parity = wt % 2
    assert np.all(W[:, 0] == 0)
    two_n = pow(2, n, P)
    assert W[:, 1].tolist() == [two_n, 0, n*two_n % P, 0]
    for j in range(4):
        assert np.all(W[j, parity == j % 2] == 0)

    # Check the three-character formula directly on one pair from each parity class.
    k = np.arange(N)
    for a, b in [(3, high | 2), (3, high), (1, high)]:
        for u, v in [(0, 0), (0, 1), (1, 0), (1, 1)]:
            fiber = (parity[a & k] == u) & (parity[b & k] == v)
            assert fiber.sum() == N // 4
            direct = 4 * rows[:, fiber].sum(axis=1)
            via_w = (-1)**u*W[:, a] + (-1)**v*W[:, b] + (-1)**(u+v)*W[:, a ^ b]
            assert np.all((direct - via_w) % P == 0)

    masks = np.flatnonzero((wt >= 1) & (wt <= 4))
    hist = np.zeros((2, 16), dtype=np.int64)
    row_bits = np.array([1, 2, 4, 8], dtype=np.uint8)[:, None]
    survivors = []
    for i in range(int(np.searchsorted(masks, high)), len(masks)):
        b = int(masks[i])
        a = masks[:i]
        A, B, C = W[:, a], W[:, b:b+1], W[:, a ^ b]
        group = (parity[a] | parity[b]).astype(np.intp)
        for u, v in [(0, 0), (0, 1), (1, 0), (1, 1)]:
            val = (-1)**u*A + (-1)**v*B + (-1)**(u+v)*C
            code = ((val % P == 0) * row_bits).sum(axis=0, dtype=np.uint8)
            hist += np.bincount(16*group + code, minlength=32).reshape(2, 16)
            survivors.extend((int(x), b, u, v) for x in a[code == 15])

    low_count = int((masks < high).sum())
    pairs = comb(len(masks), 2) - comb(low_count, 2)
    assert hist.sum() == 4*pairs
    assert hist[:, 15].sum() == len(survivors)
    print(f"n={n} masks={len(masks)} unordered_pairs={pairs} pair_targets={4*pairs}")
    for label, h in zip(("both_even", "not_both_even"), hist):
        def count(required):
            return sum(int(h[c]) for c in range(16) if c & required == required)
        print(label, "total, pass0, pass02, pass021, pass0213:",
              [count(r) for r in (0, 1, 5, 7, 15)])
        print(label, "pass1, pass13, pass130:", [count(r) for r in (2, 10, 11)])
        print(label, "pass01, pass012:", [count(r) for r in (3, 7)])

    exact_hits = 0
    for a, b, u, v in survivors:
        sums = ordinary_moments(n, a, b, u, v)
        assert all(s % P == 0 for s in sums)
        if sums == [0, 0, 0, 0]:
            print("CERTIFIED (n,a,b,u,v), ordinary moments:", (n, a, b, u, v), sums)
            exact_hits += 1
    print("four-row modular survivors:", len(survivors), "integer certificates:", exact_hits)

for m in (15, 16):
    search(m)
```
