```python
from collections import Counter
from itertools import chain, combinations
from math import comb, prod

children, size, encoding = [], [], []

def forests(weight, lo=0):
    if weight == 0:
        yield ()
        return
    for i in range(lo, len(size)):
        if size[i] > weight:
            break
        for tail in forests(weight - size[i], i):
            yield (i,) + tail

for n in range(1, 9):
    batch = list(forests(n - 1))
    for f in batch:
        children.append(f)
        size.append(n)
        encoding.append("(" + "".join(sorted(encoding[i] for i in f)) + ")")

N = len(size)
counts = [size.count(n) for n in range(1, 9)]
assert counts == [1, 1, 2, 4, 9, 20, 48, 115] and len(set(encoding)) == N
print("Rooted shapes by order:", counts)

def graph(groups):
    adj = [[] for _ in groups]
    def link(u, v):
        adj[u].append(v)
        adj[v].append(u)
    def attach(i, parent):
        v = len(adj)
        adj.append([])
        link(parent, v)
        for j in children[i]:
            attach(j, v)
    if len(groups) == 2:
        link(0, 1)
    for v, group in enumerate(groups):
        for i in group:
            attach(i, v)
    return adj

def canonical(adj):
    def rooted(v, parent):
        return "(" + "".join(sorted(rooted(w, v) for w in adj[v] if w != parent)) + ")"
    return min(rooted(v, -1) for v in range(len(adj)))

def caterpillar(adj):
    return all(sum(len(adj[w]) > 1 for w in neighbors) <= 2
               for neighbors in adj if len(neighbors) > 1)

# If the root color is k, F_T(q^k) is its conditional coloring sum.
# L(z^j)=1/(1-q^j); H_T=L(F_T)-F_T excludes the parent's color.
def side_matrix(p, q):
    g = [0] + [pow((1 - pow(q, j, p)) % p, -1, p) for j in range(1, 18)]
    H = []
    for f in children:
        F = [0, 1]
        for i in f:
            h = H[i]
            out = [0] * (len(F) + len(h) - 1)
            for j, x in enumerate(F):
                for k, y in enumerate(h):
                    out[j+k] += x*y
            F = [v % p for v in out]
        total = sum(x*y for x, y in zip(F, g)) % p
        H.append([total] + [(-x) % p for x in F[1:]])
    # M_AC = L(z H_A H_C).
    W = [[sum(x*g[1+j+k] for k, x in enumerate(h)) % p for j in range(9)]
         for h in H]
    M = [[sum(x*y for x, y in zip(h, w)) % p for w in W] for h in H]
    assert all(M[a][c] == M[c][a] for a, c in combinations(range(N), 2))
    return M, g

points = [(65537, 3), (1000000007, 2)]
(M, g1), (S, g2) = [side_matrix(*point) for point in points]
p, r = (point[0] for point in points)

# Independent edge inclusion-exclusion on representative sides, including order 17.
for a, c in [(0, 0), (3, 5), (12, 31), (99, 199)]:
    adj = graph(((a, c),))
    n = len(adj)
    parent = [-1] + [min(adj[v]) for v in range(1, n)]
    totals = [0, 0]
    for mask in range(1 << (n-1)):
        s = [1] * n
        parts = []
        for v in range(n-1, 0, -1):
            if (mask >> (v-1)) & 1:
                s[parent[v]] += s[v]
            else:
                parts.append(s[v])
        parts.append(s[0])
        sign = (-1)**mask.bit_count()
        for i, g in enumerate((g1, g2)):
            totals[i] += sign * prod(g[j] for j in parts)
    assert (totals[0] % p, totals[1] % r) == (M[a][c], S[a][c])

pairs = list(combinations(range(N), 2))
weights = Counter(size[a] + size[b] for a, b in pairs)
tested = Counter()
for u, v in combinations(sorted(weights), 2):
    tested[2+u+v] += weights[u]*weights[v]
for u, m in weights.items():
    tested[2+2*u] += comb(m+1, 2)
assert sum(tested.values()) == comb(len(pairs)+1, 2)

inverses = {x: pow(x, -1, p) for row in M for x in row if x}
first, both, classes = Counter(), Counter(), Counter()
residue_product = 1
example = None
candidates = []
for a, b in pairs:
    ma, mb, sa, sb = M[a], M[b], S[a], S[b]
    buckets, zeros = {}, []
    for d, denom in enumerate(mb):
        if denom:
            key = ma[d] * inverses[denom] % p
            previous = chain(buckets.get(key, ()), zeros)
        else:
            previous = range(d)
        for c in previous:
            # Transposition preserves the determinant, even with repeated branches.
            if (c, d) < (a, b):
                continue
            n = 2 + size[a] + size[b] + size[c] + size[d]
            if not 21 <= n <= 34 or (ma[c]*mb[d] - ma[d]*mb[c]) % p:
                continue
            first[n] += 1
            delta = (sa[c]*sb[d] - sa[d]*sb[c]) % r
            if delta:
                residue_product = residue_product * delta % r
                if example is None:
                    example = (n, [encoding[i] for i in (a,b,c,d)], delta)
                continue
            both[n] += 1
            G, K = graph(((a,c),(b,d))), graph(((a,d),(b,c)))
            if caterpillar(G) or caterpillar(K):
                classes["at least one caterpillar"] += 1
                continue
            x, y = canonical(G), canonical(K)
            if x == y:
                classes["isomorphic noncaterpillars"] += 1
            else:
                classes["needs rational verification"] += 1
                candidates.append((n, [encoding[i] for i in (a,b,c,d)], x, y))
        if denom:
            buckets.setdefault(key, []).append(d)
        else:
            zeros.append(d)

print("(p,q) points:", points)
print("Order | parameter choices up to transposition | first-point zeros | two-point zeros")
for n in range(21, 35):
    print(n, tested[n], first[n], both[n])
print("Totals:", sum(tested[n] for n in range(21,35)), sum(first.values()), sum(both.values()))
print("Two-point zero classifications:", dict(classes))
print("Product of nonzero second residues among first-point ties, mod", r, ":", residue_product)
print("First single-point false positive (order, A/B/C/D encodings, second residue):", example)
print("Nonisomorphic noncaterpillar candidates:", len(candidates))
for candidate in candidates[:20]:
    print(candidate)
```
