```python
from itertools import product, combinations_with_replacement
from math import comb, prod

types = tuple(product((1, 2), repeat=3))
params = tuple(product((1, 2), repeat=9))
L = {p: [] for p in params}

# Each column type is (p_Ai, p_Bi, p_Ci). Store results in A,B,C row order.
for k in range(20):
    W = {
        (u, v, w): [
            (a, b, ((a+1)**u - a**u) * ((b+1)**v - b**v) * (k+1-a-b)**w)
            for a in range(k+1) for b in range(k+1-a)
        ]
        for u, v, w in types
    }
    for x, y in product(types, repeat=2):
        pair = [[0]*(k+1) for _ in range(k+1)]
        for a, b, n in W[x]:
            for c, e, m in W[y]:
                if a+c <= k and b+e <= k:
                    pair[a+c][b+e] += n*m
        # Prefix sums impose the two row budgets left by the third column.
        for i, row in enumerate(pair):
            acc = 0
            for j in range(k+1):
                acc += row[j]
                row[j] = acc + (pair[i-1][j] if i else 0)
        for z in types:
            p = tuple(col[j] for j in range(3) for col in (x, y, z))
            L[p].append(sum(n*pair[k-a][k-b] for a, b, n in W[z]))

stable = [
    v for v in product((0, 1), repeat=9)
    if sum(v[:3]) <= 1 and sum(v[3:6]) <= 1
    and all(sum(v[i::3]) <= 1 for i in range(3))
]
H, G = {}, {}
for p, counts in L.items():
    d = sum(p)
    s = d-3
    assert len(counts) == 20 and counts[0] == 1
    assert counts[1] == sum(prod(2**p[i]-1 for i in range(9) if v[i]) for v in stable)
    h = [sum((-1)**i * comb(d+1, i) * counts[n-i]
             for i in range(min(n, d+1)+1)) for n in range(20)]
    assert not any(h[s+1:])
    h = h[:s+1]
    assert h == h[::-1] and h[0] == 1
    g = []
    for i in range(s//2+1):
        g.append(h[i] - sum(comb(s-2*j, i-j)*v for j, v in enumerate(g)))
    assert all(h[n] == sum(v*comb(s-2*j, n-j) for j, v in enumerate(g)
                           if 0 <= n-j <= s-2*j) for n in range(s+1))
    H[p], G[p] = tuple(h), tuple(g)

print("labeled vectors:", len(G), "distinct gamma vectors:", len(set(G.values())))
print("i, number tested, min, max, zeros, negatives")
for i in range(1, max(map(len, G.values()))):
    vals = [g[i] for g in G.values() if len(g) > i]
    print(i, len(vals), min(vals), max(vals), vals.count(0), sum(v < 0 for v in vals))
for p in [(1,)*9, (2,)*9]:
    print("p:", p, "L through half-degree:", L[p][:len(G[p])], "h*:", H[p], "gamma:", G[p])
hits = [p for p in params if min(G[p]) < 0]
if hits:
    p = hits[0]
    print("first negative:", p, L[p], H[p], G[p])

deltas = []
for p, g in G.items():
    for j in range(9):
        if p[j] == 1:
            q = p[:j] + (2,) + p[j+1:]
            deltas.extend(G[q][i]-g[i] for i in range(1, len(g)))
print("single-class doublings, shared nonconstant coefficient comparisons:",
      len(deltas), "min increase:", min(deltas), "ties:", deltas.count(0),
      "decreases:", sum(v < 0 for v in deltas))

face = [v for v in stable if sum(v[:3]) == sum(v[3:6]) == 1
        and all(sum(v[i::3]) == 1 for i in range(3))]
def vertex_sum(indices):
    return tuple(sum(face[j][i] for j in indices) for i in range(9))
pairs = list(combinations_with_replacement(range(len(face)), 2))
fiber = [idx for idx in combinations_with_replacement(range(len(face)), 3)
         if vertex_sum(idx) == (1,)*9]
print("face vertices:", len(face), "unordered pairs:", len(pairs),
      "distinct pair sums:", len({vertex_sum(idx) for idx in pairs}))
print("all-ones cubic fiber, permutations in row notation:",
      [[tuple(1+face[j][i:i+3].index(1) for i in (0, 3, 6)) for j in idx] for idx in fiber])
```
