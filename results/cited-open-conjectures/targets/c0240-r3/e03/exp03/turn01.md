```python
from collections import Counter
from itertools import combinations, product

n = 19
B = {0, 1, 2, 5, 6, 9, 10, 14}
full = (1 << n) - 1
benchmark = 1 << (n - len(B))
edges = [sum(1 << ((i + s) % n) for i in B) for s in range(n)]
overlap = [(edges[0] & e).bit_count() for e in edges]
shifts = sorted(range(1, n), key=lambda s: (-overlap[s], s))[:6]
print("selected (shift, overlap):", [(s, overlap[s]) for s in shifts])

# A nontransversal is exactly a submask of some translate's complement.
miss = bytearray(1 << n)
miss[0] = 1
for e in edges:
    d = full ^ e
    h = d
    while h:
        miss[h] = 1
        h = (h - 1) & d

blocker = []
for m in range(1, full + 1):
    if miss[m]:
        continue
    z = m
    while z:
        bit = z & -z
        if not miss[m ^ bit]:
            break
        z ^= bit
    else:
        blocker.append(tuple(i for i in range(n) if m >> i & 1))
print("minimal transversals by size:", sorted(Counter(map(len, blocker)).items()))

def split_cost(T, w):
    sums = 1
    total = 0
    for i in T:
        sums |= sums << w[i]
        total += w[i]
    lower = sums & ((1 << (total // 2 + 1)) - 1)
    return total - (lower.bit_length() - 1)

def hole_count(w, R):
    dp = [1] + [0] * R
    for v in w:
        for j in range(R, v - 1, -1):
            dp[j] += dp[j - v]
    return sum(dp)

rows = []
pair_max = {}
for s, t in combinations(sorted(shifts), 2):
    for a, b, c in product((1, 3, 7), repeat=3):
        w = tuple(1 + a * ((edges[0] >> i) & 1)
                    + b * ((edges[s] >> i) & 1)
                    + c * ((edges[t] >> i) & 1) for i in range(n))
        L, T = min((split_cost(T, w), T) for T in blocker)
        count = hole_count(w, L - 1)
        rows.append((count, (s, t, a, b, c), w, L, T))
        pair_max[s, t] = max(pair_max.get((s, t), 0), count)

assert len(rows) == 405
hist = Counter(r[0] for r in rows)
best = max(hist)
print("cases, minimum, maximum, benchmark, strictly above:",
      len(rows), min(hist), best, benchmark, sum(k for v, k in hist.items() if v > benchmark))
print("largest counts and frequencies:", sorted(hist.items(), reverse=True)[:8])
print("maximum by shift pair:", sorted(pair_max.items()))

winners = [r for r in rows if r[0] == best]
print("maximizing (s,t,a,b,c):", [r[1] for r in winners])
count, params, w, L, T = winners[0]
print("representative:", params, "w =", w, "L =", L, "count =", count)

for k in range(len(T) + 1):
    for A in combinations(T, k):
        C = tuple(i for i in T if i not in A)
        u, v = sum(w[i] for i in A), sum(w[i] for i in C)
        if max(u, v) == L:
            break
    else:
        continue
    break
else:
    raise AssertionError("no split at the computed cutoff")
diff = {(i - j) % n for i in A + C for j in B}
assert diff == set(range(n))
print("first failing holes and weights:", A, u, C, v, "; union minus B =", sorted(diff))

# Independently verify the winning family directly against the definition.
holes = [(0, 0)]
for i, v in enumerate(w):
    holes += [(h | (1 << i), q + v) for h, q in holes if q + v < L]
assert len(holes) == count
covers = sorted({sum(1 << s for s, e in enumerate(edges) if not h & e)
                 for h, _ in holes})
assert 0 not in covers and all(x & y for x, y in combinations(covers, 2))
print("directly certified unordered hole pairs including self:", count * (count + 1) // 2)
print("winner's hole counts by cardinality:", sorted(Counter(h.bit_count() for h, _ in holes).items()))
```
