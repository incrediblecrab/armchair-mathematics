```python
from functools import cache
from math import prod
import numpy as np

W = 20

def shapes(weight, largest):
    if weight == 0:
        yield ()
        return
    for i in range(min(weight, largest), 0, -1):
        for v in range(1, weight // i + 1):
            for tail in shapes(weight - i*v, i - 1):
                yield ((i, v),) + tail

@cache
def splits(v, colours):
    if colours == 1:
        return ((v,),)
    return tuple((a,) + t for a in range(v + 1)
                 for t in splits(v - a, colours - 1))

@cache
def choices(v, colours):
    return np.array(splits(v, colours), dtype=np.int16)

def classify(shape, n):
    m = 2*n - 1
    blocks = [choices(v, n - i % 2) for i, v in shape]
    count = prod(len(b) for b in blocks)
    ids = np.arange(count)
    # Any path meeting a nonzero cell stays within m-1 steps of it.
    upper = (shape[0][0] if shape else 0) + m - 1
    width = (upper + 1) // 2 + 1
    f = np.zeros((m, count, width), dtype=np.int16)
    # Slot j means size 2j on odd colours, 2j-1 on even colours.
    f[0, :, 0] = f[-1, :, 0] = 1
    f[1::2, :, 0] = 2
    capped = np.ones(count, dtype=bool)
    stride = 1
    for (i, v), b in zip(shape, blocks):
        allocation = b[(ids // stride) % len(b)]
        stride *= len(b)
        f[i % 2::2, :, (i + 1)//2] = allocation.T
        capped &= allocation.max(axis=1) <= 2

    h = f[0].copy()
    for r in range(1, m):
        adjacent = np.maximum(h[:, :-1], h[:, 1:])
        if r % 2:
            h[:, 1:] = adjacent
        else:
            h[:, :-1] = adjacent
        h += f[r]
    admissible = h.max(axis=1) <= 2*n
    return (count, int(capped.sum()), int(admissible.sum()),
            int((admissible & ~capped).sum()), int((capped & ~admissible).sum()))

def product_coeffs(n, rhs):
    profile = (1,) + (2,)*(n-1) + (1,)
    M = 2*sum(profile) + 2*n
    lam = [sum(profile[i:]) for i in range(1, n+1)]
    e = [n-1 + int(r % 2 == 0) for r in range(M)]
    if rhs:
        e[0] -= n
        for i in range(n):
            for j in range(i+1, n):
                for a in (lam[i]-lam[j]+j-i, lam[i]+lam[j]+2*n-i-j-1):
                    assert 0 < a < M
                    e[a] -= 1
                    e[M-a] -= 1
        assert all(e[r] == (n-1 + int(r % 2 == 0) if r % 3 else 0)
                   for r in range(M))
    p = [1] + [0]*W
    for i in range(1, W+1):
        for _ in range(e[i % M]):
            for w in range(i, W+1):
                p[w] += p[w-i]
    return p

for n in (3, 4):
    unrestricted = product_coeffs(n, False)
    rhs = product_coeffs(n, True)
    print(f"n={n}, k={2*n}")
    print("weight  admissible_not_capped  capped_not_admissible  admissible  RHS")
    for w in range(W+1):
        total, cap, adm, left, right = map(sum, zip(
            *(classify(s, n) for s in shapes(w, w))))
        assert total == unrestricted[w] and cap == rhs[w]
        assert adm - rhs[w] == left - right
        print(w, left, right, adm, rhs[w])
```
