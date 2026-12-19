```python
from itertools import product
from math import comb

def rep(z):
    return min(((z << j) | (z >> (6 - j))) & 63 for j in range(6))

R = sorted({rep(z) for z in range(64)})
orbit = [R.index(rep(z)) for z in range(64)]
size = [orbit.count(i) for i in range(len(R))]
rank = [z.bit_count() for z in R]
opp = [orbit[z ^ 63] for z in R]
pairs = [(i, j) for i, j in enumerate(opp) if i < j]
edges = sorted({tuple(sorted((orbit[z], orbit[z ^ (1 << j)])))
                for z in range(64) for j in range(6)})
print("orbit order:", " ".join(f"{z:06b}" for z in R))
print("sizes:", size, "complement pairs:", pairs,
      "fixed:", [i for i, j in enumerate(opp) if i == j])

def K(m):
    r = m if m % 2 else m - 1
    return (1 << (m - r)) * sum(comb(r, k) for k in range((r - 3)//2 + 1))

products = {m: K(m) * K(34-m) for m in range(3, 32)}
M = max(products.values())
print("product maximum:", M, "splits:", [(m, 34-m) for m in products if products[m] == M])

weights = {}
for a in range(11, 15):
    b = 28 - a
    weights[a] = [
        [s * sum(comb(a, x) * comb(b, y)
                 for x in range(a + 1) for y in range(b + 1)
                 if x - y + 14 - a + h >= 3 + abs(x + y + k - 17))
         for h in range(-3, 4)]
        for s, k in zip(size, rank)
    ]

affine = {tuple(d * (k - 3) for k in rank) for d in (-1, 0, 1)}
counts = dict.fromkeys(("all", "nonaffine", "pattern-sensitive"), 0)
best = {}
for values in product(range(-3, 4), repeat=len(pairs)):
    H = [0] * len(R)
    for (i, j), h in zip(pairs, values):
        H[i], H[j] = h, -h
    if any(abs(H[i] - H[j]) > 1 for i, j in edges):
        continue
    H = tuple(H)
    groups = ["all"]
    if H not in affine:
        groups.append("nonaffine")
    if len(set(zip(rank, H))) > len(set(rank)):
        groups.append("pattern-sensitive")
    for g in groups:
        counts[g] += 1
    for a, W in weights.items():
        score = sum(row[h + 3] for row, h in zip(W, H))
        for g in groups:
            key = a, g
            if key not in best or score > best[key][0]:
                best[key] = (score, 1, H)
            elif score == best[key][0]:
                old, ties, witness = best[key]
                best[key] = (old, ties + 1, min(witness, H))

print("assignments before edge filter:", 7**len(pairs), "feasible tables:", counts)
for (a, g), (score, ties, H) in sorted(best.items()):
    b = 28 - a
    h = [H[i] for i in orbit]
    assert all(h[z] == -h[z ^ 63] for z in range(64))
    assert all(abs(h[z] - h[z ^ (1 << j)]) <= 1 for z in range(64) for j in range(6))
    # Independently split the absolute-value test into x >= L[z], y <= U[z].
    L = [(a + 6 - z.bit_count() - h[z] + 1)//2 for z in range(64)]
    U = [(b - z.bit_count() + h[z])//2 for z in range(64)]
    assert all(0 <= l <= a and 0 <= u <= b for l, u in zip(L, U))
    assert score == sum(sum(comb(a, x) for x in range(l, a + 1)) *
                        sum(comb(b, y) for y in range(u + 1)) for l, u in zip(L, U))
    ones = min((z & t).bit_count() + max(0, L[z] + L[t] - a)
               for z in range(64) for t in range(64))
    zeros = min((63 ^ (z | t)).bit_count() + max(0, b - U[z] - U[t])
                for z in range(64) for t in range(64))
    assert min(ones, zeros) >= 3
    print((a, b), g, "max:", score, "M-max:", M-score, "ties:", ties,
          "min common ones/zeros:", (ones, zeros), "heights:", H)
```
