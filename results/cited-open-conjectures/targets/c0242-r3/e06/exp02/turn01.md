```python
from itertools import combinations
from math import comb
import numpy as np

P = 1_000_000_007

def walsh(row):
    w = row.copy()
    h = 1
    while h < len(w):
        blocks = w.reshape(-1, 2 * h)
        left = blocks[:, :h].copy()
        right = blocks[:, h:].copy()
        blocks[:, :h] = (left + right) % P
        blocks[:, h:] = (left - right) % P
        h *= 2
    return w

for d in (15, 16):
    n = (1 << d) - 1
    k = np.arange(n + 1, dtype=np.int64)
    parity = np.array([i.bit_count() & 1 for i in range(n + 1)], dtype=np.int64)
    A = k[parity == 0]

    b = 1
    row = np.empty(n + 1, dtype=np.int64)
    row[0] = b
    for i in range(1, n + 1):
        b = b * (n + 1 - i) * pow(i, -1, P) % P
        row[i] = b
    assert np.array_equal(row, row[::-1])
    row2 = row * ((n - 2*k)**2 % P) % P
    W0, W2 = walsh(row), walsh(row2)
    assert W0[0] == pow(2, n, P) and W2[0] == n * pow(2, n, P) % P
    assert not W0[parity == 1].any() and not W2[parity == 1].any()

    # Check the four-character expansion against moments from binary F itself.
    for a, u, v in [(0, (1 << (d-1)) | 1, 6),
                    (n ^ (n if d % 2 else 0), (1 << (d-1)) | 2, 5),
                    (9, (1 << (d-1)) | 4, 3)]:
        y = 1 - 2*(parity[k & a] ^ (parity[k & u] & parity[k & v]))
        alt = 1 - 2*(k & 1)
        F = (1 + alt*y)//2
        assert np.all(F + F[::-1] == 1)
        for weights, W in ((row, W0), (row2, W2)):
            direct = int((weights * alt * F).sum())
            four = int(W[a] + W[a ^ u] + W[a ^ v] - W[a ^ u ^ v])
            assert (4*direct - four) % P == 0

    tested = mass = square = joint = 0
    mass_examples, joint_examples = [], []
    for i in range(d - 1):
        u = (1 << (d - 1)) | (1 << i)
        Au = A ^ u
        base0 = W0[A] + W0[Au]
        base2 = W2[A] + W2[Au]
        for j, h in combinations((t for t in range(d - 1) if t != i), 2):
            v = (1 << j) | (1 << h)
            Av, Auv = A ^ v, Au ^ v
            z0 = (base0 + W0[Av] - W0[Auv]) % P == 0
            z2 = (base2 + W2[Av] - W2[Auv]) % P == 0
            both = z0 & z2
            tested += len(A)
            mass += np.count_nonzero(z0)
            square += np.count_nonzero(z2)
            joint += np.count_nonzero(both)
            mass_examples.extend((int(a), u, v) for a in A[z0][:12-len(mass_examples)])
            joint_examples.extend((int(a), u, v) for a in A[both][:12-len(joint_examples)])
    assert tested == (1 << (d-1)) * (d-1) * comb(d-2, 2)
    print(f"n={n} triples={tested} mass_zeros_mod_P={mass} "
          f"square_zeros_mod_P={square} joint_zeros_mod_P={joint}")
    print("first mass hits (a,u,v):", mass_examples)
    print("first joint hits (a,u,v):", joint_examples, flush=True)
```
