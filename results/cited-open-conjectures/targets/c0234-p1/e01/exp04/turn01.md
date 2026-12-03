```python
from math import prod
import numpy as np

base = (-2, 1, 1) * 3

# Enumerate the cyclic matchings before reducing their signed sums modulo 5.
M = [0] * 5
for mask in range(1 << 9):
    rotated = ((mask << 1) & 511) | (mask >> 8)
    if not mask & rotated:
        M[mask.bit_count()] += prod(z for i, z in enumerate(base) if mask >> i & 1)
print("base integer matching sums M_0,...,M_4:", M)

def path_sums(edges, J):
    prev = np.zeros(J + 1, dtype=np.int16)
    prev[0] = 1
    older = prev.copy()
    for z in edges:
        nxt = prev.copy()
        nxt[1:] = (prev[1:] + z * older[:-1]) % 5
        older, prev = prev, nxt
    return prev

def terminal_edge(z, k):
    # Recover the half-word and its swapped, scaled second half.
    w = [1]
    for h in z[:-1]:
        w.append(pow((h * w[-1]) % 5, -1, 5))
    lam = z[-1] * w[-1] * w[0] % 5
    alpha = w + [a * (lam if i % 2 else pow(lam, -1, 5)) % 5
                 for i, a in enumerate(w)]

    # Start at the zero edge. Each increment fixes the new neighbor's
    # color; solve adjacency equation (1) in increasing coordinate order.
    l, r = [0] * (k + 1), [0] * (k + 1)
    for u, v in zip(alpha[::2], alpha[1::2]):
        l[0] = (l[0] + u) % 5
        l[1] = l[2] = (r[0] * l[0] - r[2]) % 5
        for i in range(3, k + 1):
            rhs = r[0] * l[i-2] if i % 4 >= 2 else l[0] * r[i-2]
            l[i] = (rhs - r[i]) % 5
        r[0] = (r[0] + v) % 5
        for i in range(2, k + 1):
            rhs = r[0] * l[i-2] if i % 4 >= 2 else l[0] * r[i-2]
            r[i] = (rhs - l[i]) % 5
    return lam, l, r

for s in (1, 5, 25, 125):
    z = base * s
    n, k = len(z), 2 * len(z) - 4
    # Separate matchings omitting the wrap edge from those containing it.
    m = path_sums(z[:-1], n // 2)
    m[1:] = (m[1:] + z[-1] * path_sums(z[1:-2], n // 2)[:-1]) % 5
    terms = [(n - 2*j, int(a)) for j, a in enumerate(m) if a]
    lam, l, r = terminal_edge(z, k)
    first = lambda v: next(((i, a) for i, a in enumerate(v) if a), None)
    print(f"s={s}, k={k}, target length={2*n}, (degree,coefficient)={terms}, "
          f"lambda={lam}, first nonzero (index,value) on L/R={first(l)}/{first(r)}")
    assert terms == [(9*s, 1), (3*s, 4)]
    assert any(l) or any(r)
```
