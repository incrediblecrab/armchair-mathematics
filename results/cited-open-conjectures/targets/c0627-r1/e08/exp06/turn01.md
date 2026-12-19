```python
from collections import Counter
from itertools import combinations
from math import comb, prod
import numpy as np

def mul(a, b):
    v = 0
    while b:
        if b & 1:
            v ^= a
        b >>= 1
        a <<= 1
        if a & 64:
            a ^= 0b1000011  # z^6 + z + 1
    return v

H, L = list(range(0, 49, 2)), list(range(1, 26, 2))
A = H + L
powers = {}
for x in A:
    p = [1]
    for _ in range(7):
        p.append(mul(p[-1], x))
    powers[x] = p
b = [x | (powers[x][3] << 6) for x in A]
assert len({u ^ v for u, v in combinations(b, 2)}) == comb(len(A), 2)
print("length, distinct pair XORs, maximum even-selection length:",
      3*len(H) + len(L), comb(len(A), 2), 2*len(H))

# Exact counts of heavy subsets by prefix, size, and XOR; also retain traceback.
n = len(H)
idx = np.arange(4096)
P = np.zeros((n+1, n+1, 4096), dtype=np.int32)
P[0, 0, 0] = 1
for i in range(n):
    P[i+1] = P[i]
    P[i+1, 1:i+2] += P[i, :i+1][:, idx ^ b[i]]
print("|B_m| for m=0..25:", np.count_nonzero(P[n], axis=1).tolist())

# Kernel of the four field power sums together with even cardinality.
piv, deps = {}, []
for i, x in enumerate(A):
    v = (1 << 24) | sum(powers[x][d] << (6*j) for j, d in enumerate((1, 3, 5, 7)))
    mask = 1 << i
    while v:
        j = v.bit_length()-1
        if j not in piv:
            piv[j] = v, mask
            break
        w, e = piv[j]
        v ^= w
        mask ^= e
    if not v:
        deps.append(mask)

rows = [sum(((v >> j) & 1) << i for i, v in enumerate(b)) for j in range(12)]
eligible, hits = Counter(), Counter()
profiles = 0
best = None
D = 0
for t in range(1 << len(deps)):
    if t:
        D ^= deps[(t & -t).bit_length()-1]
    s = D.bit_count()
    m = (52-s)//2
    if not 0 <= m <= n:
        continue
    eligible[s] += 1
    c = sum((((D & row).bit_count() >> 1) & 1) << j for j, row in enumerate(rows))
    count = int(P[n, m, c])
    if not count:
        continue
    hits[s] += 1
    profiles += count
    # Prefer the simple parity set {0,2,...,30} if it completes.
    score = (D != (1 << 16)-1, s, D)
    if best is None or score < best[0]:
        best = score, D, m, c, count

print("joint kernel dimension:", len(deps))
print("by |D|: (eligible masks, completing masks):",
      {s: (eligible[s], hits[s]) for s in sorted(eligible)})
print("number of multiplicity profiles valid for every lift:", profiles)
assert best is not None, "No common witness; parameter-dependent masks must be tested next."
_, D, m, c, count = best

j, u = m, c
Y = set()
for i in reversed(range(n)):
    if P[i, j, u]:
        continue
    assert j and P[i, j-1, u ^ b[i]]
    Y.add(H[i])
    j, u = j-1, u ^ b[i]
assert (j, u) == (0, 0)
X = [((D >> i) & 1) + 2*(x in Y) for i, x in enumerate(A)]
caps = [3]*n + [1]*len(L)
assert sum(X) == 52 and all(0 <= h <= cap for h, cap in zip(X, caps))
base = [sum(h*((v >> j) & 1) for h, v in zip(X, b)) for j in range(12)]
print("D:", [x for i, x in enumerate(A) if D >> i & 1])
print("H minus Y:", sorted(set(H)-Y))
print("m, carry (packed LSB first), completing Y count:", m, c, count)
print("ordinary base coordinate sums:", base)
print("indexed witnesses from this one profile:", prod(comb(a, h) for a, h in zip(caps, X)))

# Direct group-coordinate verification. Each half depends on just one parameter.
for off, d in ((0, 5), (6, 7)):
    for a in range(64):
        twist = [mul(a, powers[x][d]) for x in A]
        for j in range(6):
            assert (base[off+j] + 2*sum(h*((v >> j) & 1)
                                         for h, v in zip(X, twist))) % 4 == 0
print("parameter pairs verified for this profile:", 64**2)

# Exact indexed subtotal for the chosen D, summed over all completing Y.
W = np.zeros((m+1, 4096), dtype=np.int64)
W[0, 0] = 1
for i in range(n):
    odd = (D >> i) & 1
    V = comb(3, odd)*W
    V[1:] += comb(3, odd+2)*W[:-1, idx ^ b[i]]
    W = V
print("indexed subtotal for the chosen D (not total N_52):", int(W[m, c]))
```
