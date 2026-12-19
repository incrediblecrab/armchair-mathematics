```python
from collections import defaultdict
from math import comb, isqrt
import numpy as np

n, m = 65524, 1023
p, h, L = n - 3, n // 2, (m - 1) // 2
Q = 1_000_003
assert p % 30 == 1 and all(p % d for d in range(2, isqrt(p) + 1))

# Power in (Z/QZ)[x]/(x^m-1). This bound rules out int64 overflow.
assert m * (Q - 1)**2 < 2**63
def square(r):
    s = np.convolve(r, r) % Q
    t = s[:m].copy()
    t[:m-1] += s[m:]
    return t % Q

def step(r):
    return (np.roll(r, 1) + np.roll(r, -1) - 2*r) % Q

r = np.zeros(m, dtype=np.int64)
r[0] = 1
for bit in bin(h - 1)[2:]:
    r = square(r)
    if bit == "1":
        r = step(r)
V, W = list(map(int, step(r))), list(map(int, r))

# Independent integer computation: fold x^(-j)(1-x)^(2j) by residue.
def integer_row(j):
    row = [0] * m
    term = 1
    for k in range(2*j + 1):
        row[(k - j) % m] += term
        if k < 2*j:
            term = (-term * (2*j - k)) // (k + 1)
    return row

U, T = integer_row(h), integer_row(h - 1)
assert [u % Q for u in U] == V and [t % Q for t in T] == W
assert all(U[i] == U[-i] and T[i] == T[-i] for i in range(m))

def search(both):
    def key(a, b, sign):
        x = sign * (V[a] + V[b]) % Q
        return (x, sign * (W[a] + W[b]) % Q) if both else x

    seen = defaultdict(list)
    modular = exact = 0
    examples = []
    # Insert precisely the left pairs a<b<c, so each quadruple is counted once.
    for c in range(3, L):
        b = c - 1
        for a in range(1, b):
            seen[key(a, b, 1)].append((a, b))
        for d in range(c + 1, L + 1):
            for a, b in seen.get(key(c, d, -1), ()):
                modular += 1
                A = (a, b, c, d)
                if sum(U[i] for i in A) or (both and sum(T[i] for i in A)):
                    continue
                exact += 1
                if len(examples) < 3:
                    examples.append(A)
    return modular, exact, examples

top = search(False)
joint = search(True)
print("n, p, m, offsets, unordered pairs, four-offset profiles:",
      n, p, m, L, comb(L, 2), comb(L, 4))
print("modulus:", Q, "vectors at offsets 1 and 511:", [(V[i], W[i]) for i in (1, L)])
print("top row only (modular hits, integer hits, examples):", top)
print("both rows (modular hits, integer hits, examples):", joint)
print("exact deficit histogram:", {0: comb(L, 4)-top[1], 2: top[1]-joint[1], 4: joint[1]})

for A in joint[2]:
    selected = set(A) | {(-a) % m for a in A}
    count = sum((k-h) % m in selected for k in range(2, p+2))
    assert 0 < count < p
    print("certificate: offsets, D^n F(0), D^(n-2) F(1), D^(p-1) F(2) mod p:",
          A, 2*sum(U[a] for a in A), 2*sum(T[a] for a in A), count)
```
