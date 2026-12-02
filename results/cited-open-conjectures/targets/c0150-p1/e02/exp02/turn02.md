```python
from itertools import combinations
from collections import Counter
import numpy as np

# A rooted type is the sorted tuple of its child type IDs.
children, size = [], []
def forests(remaining, first):
    if remaining == 0:
        yield ()
        return
    for i in range(first, len(size)):
        if size[i] > remaining:
            break
        for tail in forests(remaining - size[i], i):
            yield (i,) + tail

counts = []
for n in range(1, 7):
    layer = sorted(forests(n - 1, 0))
    children.extend(layer)
    size.extend([n] * len(layer))
    counts.append(len(layer))
assert counts == [1, 1, 2, 4, 9, 20]
triples = list(combinations(range(len(size)), 3))
assert len(triples) == 7770

leaf = children.index(())
path = leaf
for _ in range(4):
    path = children.index((path,))
p2 = children.index((leaf,))
p3 = children.index((p2,))
control = (path, children.index(tuple(sorted((leaf, p3)))), children.index((p2, p2)))
a, b, c = np.array(triples + [control], dtype=np.intp).T

# Evaluate z-polynomials simultaneously at 64 distinct roots of unity.
# For deg Q <= 57, weights @ Q(nodes) equals L(zQ) exactly modulo p.
p = 167772161
q = pow(2, -1, p)
omega = pow(3, (p - 1) // 64, p)
assert pow(omega, 32, p) == p - 1 and 64 * (p - 1)**2 < 2**63
nodes = [pow(omega, j, p) for j in range(64)]
mom = [pow(1 - pow(q, k, p), -1, p) for k in range(1, 59)]
weights = [pow(64, -1, p) * sum(v * pow(x, -k, p) for k, v in enumerate(mom)) % p
           for x in nodes]
assert all(sum(h * pow(x, k, p) for x, h in zip(nodes, weights)) % p == v
           for k, v in enumerate(mom))
z = np.array(nodes, dtype=np.int64)
w = np.array(weights, dtype=np.int64)

def send(Q):
    F = (Q @ w) % p
    return (F[..., None] - (Q * z) % p) % p

G, branch_F = [], []
for ch in children:
    Q = np.ones(64, dtype=np.int64)
    for i in ch:
        Q = Q * G[i] % p
    G.append(send(Q))
    branch_F.append(int(Q @ w) % p)
G = np.stack(G)
assert len({branch_F[i] for i in control}) == 1

def side(H, i, j, k):
    Q = H[i, j] * H[j, k] % p
    Q = Q * H[k, i] % p
    return (Q @ w) % p

# The interpolation variable t perturbs only the nine slots; G0=1.
samples = []
for t in range(10):
    W = (1 + t * (G - 1)) % p
    H = send((W * W % p)[:, None, :] * W[None, :, :] % p)
    left, right = side(H, a, b, c), side(H, a, c, b)
    samples.append((left - right) % p)
    if t == 1:
        control_full = int(left[-1]), int(right[-1])
samples = np.stack(samples)

# Nine slots imply degree <= 9. Recover every t coefficient.
basis = []
for i in range(10):
    v, den = [1], 1
    for j in range(10):
        if j != i:
            v = [((v[k-1] if k else 0) - j*(v[k] if k < len(v) else 0)) % p
                 for k in range(len(v) + 1)]
            den *= i - j
    basis.append([x * pow(den, -1, p) % p for x in v])
coeff = (np.array(basis, dtype=np.int64).T @ samples) % p
assert not coeff[:3].any()
assert all(np.array_equal(np.array([pow(t, k, p) for k in range(10)], dtype=np.int64)
                          @ coeff % p, samples[t]) for t in range(10))

full = samples[1, :-1]
cubic = coeff[3, :-1]
def square_product(arr):
    v = 1
    for x in arr:
        v = v * int(x) % p
    return v*v % p

def shape(i):
    return "(" + "".join(shape(j) for j in children[i]) + ")"

hist = Counter(next((k for k in range(10) if col[k]), None) for col in coeff[:, :-1].T)
print("rooted counts by order:", counts, "triples:", len(triples))
print("p:", p, "q=1/2:", q, "baseline G0=1")
print("first unequal perturbation coefficient:", dict(hist))
print("cubic ties:", int(np.count_nonzero(cubic == 0)), "full ties:", int(np.count_nonzero(full == 0)))
print("products of squared differences modulo p (cubic, full):", square_product(cubic), square_product(full))
print("P5 endpoint/neighbor/middle control: t=1 (left,right):", control_full,
      "cubic difference:", int(coeff[3, -1]))
for i in np.flatnonzero(full == 0):
    print("full tie, rooted parenthesis codes:", [shape(j) for j in triples[i]])
```
