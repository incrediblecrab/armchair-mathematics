```python
from itertools import product
from math import comb
import numpy as np

q, r = 3, 6
target = r * q
G = np.array(list(product(range(q), repeat=r)), dtype=np.int64)
radix = q ** np.arange(r - 1, -1, -1)
C = np.array(list(product((1, 2), repeat=r)), dtype=np.int64)

def ids(v):
    return (v % q) @ radix

def suffix(v):
    return np.cumsum(v[..., ::-1], axis=-1)[..., ::-1] - v

def indexed_counts(seq):
    P = np.zeros((len(seq) + 1, len(G)), dtype=np.int64)
    P[0, 0] = 1
    for i, g in enumerate(seq):
        P[1:i+2] += P[:i+1][:, ids(G - g)]
    return P

basis = np.vstack((np.zeros((1, r), dtype=int), np.eye(r, dtype=int)))
A = np.vstack((np.repeat(basis, q - 1, axis=0), np.ones((1, r), dtype=int)))
P = indexed_counts(A)
assert list(P.sum(axis=1)) == [comb(len(A), j) for j in range(len(A) + 1)]
assert comb(2 * len(A), target) < 2**63

# Split an indexed subsequence by its second-block size b and preimage sum z.
# Its first-block sum must be -L(z)-b*w.
Lids = ids(C[:, None, :] * G + suffix(G))
neg_sum = ids(-G[:, None, :] - G[None, :, :])
N = np.zeros((len(C), len(G)), dtype=np.int64)
for b in range(target - len(A), len(A) + 1):
    image = np.empty_like(N)
    image[np.arange(len(C))[:, None], Lids] = P[b]
    if b % q == 0:
        N += (image @ P[target-b, neg_sum[0]])[:, None]
    else:
        N += image @ P[target-b, neg_sum[ids(b * G)]].T

print("q=3 parameter tuples:", N.size, "with N_18=0:", np.count_nonzero(N == 0))
for label, value in (("minimum", N.min()), ("maximum", N.max())):
    i, j = np.argwhere(N == value)[0]
    c, w = C[i], G[j]
    S = np.vstack((A, (w + A*c + suffix(A)) % q))
    assert indexed_counts(S)[target, 0] == value
    print(label, int(value), "attained", np.count_nonzero(N == value),
          "times; example c =", c.tolist(), "w =", w.tolist())

# Test a uniform witness: start with full A, remove q terms, add 2q from
# f(A). Only types 0,e1,e2 are changed, and 2q*w vanishes for every w.
for Q in (3, 9, 27, 81, 243):
    units = [d for d in range(1, Q) if d % 3]
    checked = 0
    for d1, d2 in product(units, repeat=2):
        s = 2 if d1 == 1 else pow(d1, -1, Q)
        take = (Q + 1 - s, s, Q - 1)
        a1, a2 = (d1*s - 1) % Q, Q - d2
        remove = (Q - a1 - a2, a1, a2)
        assert all(0 <= n < Q for n in take + remove)
        assert sum(remove) == Q and sum(take) == 2*Q
        assert (d1*take[1] + take[2] - remove[1]) % Q == 0
        assert (d2*take[2] - remove[2]) % Q == 0
        assert (2*Q + 1)*(Q - 1) + 1 - sum(remove) + sum(take) == 2*Q**2
        checked += 1
    print("q =", Q, "uniform witness verified for all", checked,
          "leading diagonal pairs; independent of w and later diagonal entries")
```
