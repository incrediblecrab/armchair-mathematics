```python
from itertools import combinations

n = 29
B = sorted({a + b for a in (0, 1, 2) for b in (0, 6, 12)})
T = sorted({(a + b) % n for a in (0, 2, 12) for b in (-1, 1, -6, 6)})
k = len(T)
assert (len(B), k) == (9, 10)
C = [sum(1 << ((b + s) % n) for b in B) for s in range(n)]
N = 1 << k
U = [0] * N
for p in range(1, N):
    bit = p & -p
    U[p] = U[p ^ bit] | C[T[bit.bit_length() - 1]]

z = [1 << (n - u.bit_count()) for u in U]
w = z.copy()
for i in range(k):
    bit = 1 << i
    for p in range(N):
        if not p & bit:
            w[p] -= w[p | bit]
assert min(w) >= 0 and sum(w) == 1 << n

M = [sum(1 << s for s in range(n) if c & u == c) for u in U for c in ()]
M = [sum(1 << s for s, c in enumerate(C) if c & u == c) for u in U]
for p in range(N):
    measured = sum(1 << i for i, t in enumerate(T) if M[p] >> t & 1)
    assert (w[p] > 0) == (measured == p)
V = [p for p in range(N) if w[p] and M[p]]
print("B, T:", B, T)
print("eligible profiles by measured size: (size, count, total weight)")
for j in range(1, k + 1):
    level = [p for p in V if p.bit_count() == j]
    print(j, len(level), sum(w[p] for p in level))

def profile(shifts):
    return sum(1 << T.index(s % n) for s in shifts)

a, b = profile((-1, 1)), profile((-6, 6))
assert a in V and b in V and not (a & b)
print("proposed edge: weights, shared shifts:",
      w[a], w[b], [s for s in range(n) if (M[a] & M[b]) >> s & 1])
print("compatible unordered pairs with disjoint measured profiles:",
      sum(1 for p, q in combinations(V, 2) if not (p & q) and M[p] & M[q]))

# A clique containing a singleton profile is confined to its shift's star.
stars = []
for i, t in enumerate(T):
    assert M[1 << i] == 1 << t and w[1 << i] > 0
    star = [p for p in V if M[p] >> t & 1]
    stars.append(sum(w[p] for p in star))
assert stars == [1 << (n - len(B))] * k
print("exact singleton-anchored optima:", stars)

# Without any singleton, even taking every remaining profile gives an upper bound.
multi = sum(w[p] for p in V if p.bit_count() >= 2)
pair_bound = sum(z[(1 << i) | (1 << j)] for i, j in combinations(range(k), 2))
assert multi <= pair_bound
print("singleton-free upper bound:", multi, "independent pair-union bound:", pair_bound)
lower, upper = max(stars), max(max(stars), multi)
print("certified optimum bounds:", lower, upper)
if lower == upper:
    print("Maximum clique: all positive profiles containing shift", T[0],
          "; that shift witnesses every pair including diagonals.")
```
