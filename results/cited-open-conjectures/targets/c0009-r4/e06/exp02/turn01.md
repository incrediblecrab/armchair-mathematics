```python
import numpy as np
from itertools import combinations, product

Q = (0, 2, 4, 6, 7, 32, 33, 35, 37, 39)
L = np.array([0, 6, 0, 6, 0, 6, 0, 0])
U = np.array([7, 7, 1, 7, 1, 7, 1, 7])
v = np.arange(8)
V = tuple(range(40))

def certificate(B):
    D = np.triu(B.astype(np.int64), 1)
    C = int((np.linalg.matrix_power(D, 4) * D).sum())
    red = np.triu(~B, 1)
    I = R = red.astype(np.int64)
    for k in range(3, 11):
        # Remove the starting extreme; the next step has opposite orientation.
        I, R = (red * (R[::-1].cumsum(axis=0)[::-1] - R),
                red * (I.cumsum(axis=1) - I))
    return int(I.sum()), int(R.sum()), C

def seed(s, d, e, t):
    links = [v[None, :] >= L[:, None] + s,
             v[None, :] >= v[:, None] + d,
             v[None, :] >= v[:, None] + e,
             v[:, None] <= U[None, :] - t]
    reach = np.eye(8, dtype=bool)
    for A in links:
        reach = reach @ A
    B = np.zeros((40, 40), dtype=bool)
    for i, j in combinations(range(5), 2):
        A = (links[i] if j == i + 1 else ~reach if (i, j) == (0, 4)
             else np.ones((8, 8), dtype=bool))
        B[8*i:8*i+8, 8*j:8*j+8] = A
        B[8*j:8*j+8, 8*i:8*i+8] = A.T
    return B

def induced(B, w):
    return B[np.ix_(w, w)]

def key(B):
    return min(np.packbits(B).tobytes(), np.packbits(B[::-1, ::-1]).tobytes())

hits = {}
for p in product(range(-1, 3), range(-2, 2), range(-2, 2), range(-1, 3)):
    B = seed(*p)
    if certificate(induced(B, Q))[:2] == (1, 1) and certificate(B) == (1, 1, 0):
        hits.setdefault(B.tobytes(), []).append(p)

print("Distinct reconstructions matching both seed copies and their support:", len(hits))
for data, pars in hits.items():
    B = np.frombuffer(data, dtype=bool).reshape(40, 40)
    banned = {key(induced(B, [x for x in V if x not in (i, j)]))
              for i, j in combinations(V, 2) if i in Q or j in Q}
    print("offsets (first,middle1,middle2,last)", pars,
          "blue edges", int(B.sum()//2), "ordered 38-cores up to reflection", len(banned))
    if len(banned) != 132:
        continue
    surviving = {}
    counts = [0, 0, 0]
    for q in Q:
        w = tuple(x for x in V if x != q)
        assert certificate(induced(B, w)) == (0, 0, 0)
        for k in range(39):
            order = w[k:] + w[:k]
            A = induced(B, order)
            if certificate(A) != (0, 0, 0):
                counts[0] += 1
            elif any(key(np.delete(np.delete(A, i, 0), i, 1)) in banned for i in range(39)):
                counts[1] += 1
            else:
                counts[2] += 1
                surviving.setdefault(key(A), (q, k))
    print("rotation counts (forbidden, contains excluded 38-core, new)", counts,
          "distinct new up to reflection", len(surviving),
          "representatives (deleted label, left rotation)", list(surviving.values()))
```
