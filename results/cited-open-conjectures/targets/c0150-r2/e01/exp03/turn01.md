```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb, prod

P = 998244353
children, order = [], []

def forests(remaining, first):
    if remaining == 0:
        yield ()
        return
    for i in range(first, len(order)):
        if order[i] > remaining:
            break
        for rest in forests(remaining - order[i], i):
            yield (i,) + rest

for n in range(1, 8):
    layer = list(forests(n - 1, 0))
    children.extend(layer)
    order.extend([n] * len(layer))

counts = Counter(order)
assert [counts[n] for n in range(1, 8)] == [1, 1, 2, 4, 9, 20, 48]
N = len(order)
codes = []
for ch in children:
    codes.append("(" + "".join(sorted(codes[i] for i in ch)) + ")")
assert len(set(codes)) == N == 85

def mul(a, b):
    c = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return [v % P for v in c]

def table(q):
    inv = [None] + [pow((1 - pow(q, k, P)) % P, -1, P) for k in range(1, 31)]

    # F(q^c) counts colorings with root color c. Sum each z^k over c >= 0.
    def total(F):
        assert F[0] == 0
        return sum(F[k] * inv[k] for k in range(1, len(F))) % P

    H = []
    for ch in children:
        F = [0, 1]
        for j in ch:
            F = mul(F, H[j])
        H.append([total(F)] + [(-v) % P for v in F[1:]])
    K = [[0] * N for _ in range(N)]
    for i in range(N):
        for j in range(i + 1):
            K[i][j] = K[j][i] = total([0] + mul(H[i], H[j]))
    return K, inv

def edge_subset_check(a, b, inv):
    parent = [-1]
    def attach(i, p):
        v = len(parent)
        parent.append(p)
        for j in children[i]:
            attach(j, v)
    attach(a, 0)
    attach(b, 0)
    ans = 0
    for mask in range(1 << (len(parent) - 1)):
        sizes = [1] * len(parent)
        term = (-1) ** mask.bit_count()
        for v in range(len(parent) - 1, 0, -1):
            if mask & (1 << (v - 1)):
                sizes[parent[v]] += sizes[v]
            else:
                term = term * inv[sizes[v]] % P
        ans += term * inv[sizes[0]]
    return ans % P

tables = []
for q in (3, 9):
    K, inv = table(q)
    for a, b in [(0, 0), (0, 1), (3, 7), (9, 20), (37, 84)]:
        assert K[a][b] == edge_subset_check(a, b, inv)
    tables.append(K)

def products(K, a, b, c, d):
    return (K[a][b] * K[c][d] % P,
            K[a][c] * K[b][d] % P,
            K[a][d] * K[b][c] % P)

K3, K9 = tables
by_order = Counter()
ties3 = ties9 = ties_both = 0
certificate = 1
for a, b, c, d in combinations(range(N), 4):
    n = 2 + order[a] + order[b] + order[c] + order[d]
    if not 20 <= n <= 30:
        continue
    by_order[n] += 1
    x = products(K3, a, b, c, d)
    y = products(K9, a, b, c, d)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        dx, dy = x[i] - x[j], y[i] - y[j]
        ties3 += dx == 0
        ties9 += dy == 0
        # First separating difference; zero iff both evaluations tie.
        certificate = certificate * (dx or dy) % P
        if dx == dy == 0:
            ties_both += 1
            if ties_both <= 50:
                print("TIE", n, [codes[v] for v in (a, b, c, d)],
                      ("AB|CD", "AC|BD", "AD|BC")[i],
                      ("AB|CD", "AC|BD", "AD|BC")[j], x[i], y[i])

expected = Counter()
for sizes in combinations_with_replacement(range(1, 8), 4):
    n = 2 + sum(sizes)
    if 20 <= n <= 30:
        expected[n] += prod(comb(counts[s], m) for s, m in Counter(sizes).items())
assert by_order == expected
assert (certificate == 0) == (ties_both > 0)
print("rooted limbs by order:", sorted(counts.items()))
print("quartets by assembled order:", sorted(by_order.items()))
print("quartets:", sum(by_order.values()), "pairwise comparisons:", 3*sum(by_order.values()))
print("comparison ties at 3, at 9, at both:", ties3, ties9, ties_both)
print("product of squared first-separating differences modulo", P, ":", certificate**2 % P)
```
