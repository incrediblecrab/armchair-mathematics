```python
from functools import cache
from itertools import combinations, product
import numpy as np

# Label r^i s^j by i+5j, with srs=r^{-1}.
def mul(a, b):
    return ((a % 5 + (-1 if a >= 5 else 1) * (b % 5)) % 5
            + 5 * ((a // 5) ^ (b // 5)))

def orbit(T):
    return {tuple(sorted((m * (g % 5) + h * (g // 5)) % 5 + 5 * (g // 5)
                         for g in T))
            for m in range(1, 5) for h in range(5)}

def mask(vertices):
    return sum(1 << v for v in vertices)

def reach(adj, seed, live):
    seen = todo = seed
    while todo:
        bit = todo & -todo
        todo ^= bit
        new = adj[bit.bit_length() - 1] & live & ~seen
        seen |= new
        todo |= new
    return seen

W = np.array(list(product((1, 2, 3), repeat=10)), dtype=np.int8).T.copy()
N = W.shape[1]
FULL = 1023

@cache
def weight(S):
    if not S:
        return np.zeros(N, dtype=np.int8)
    bit = S & -S
    return weight(S ^ bit) + W[bit.bit_length() - 1]

def quotient_cuts(A, B):
    cuts = []
    for S in range(1024):
        if S.bit_count() > 4 or any(C & S == C for C in cuts):
            continue
        live = FULL ^ S
        seed = live & -live
        if reach(A, seed, live) != live or reach(B, seed, live) != live:
            cuts.append(S)
    return cuts

def endpoint_cuts(A, a, b):
    # Distinguish x in a and y in b. Ordinary class i now costs
    # w_i-[i=a]-[i=b] to delete. Only x->y is removed.
    x, y = 1 << 10, 1 << 11
    H = [row | (x if row & (1 << a) else 0) | (y if row & (1 << b) else 0)
         for row in A]
    H.extend((H[a] & ~y, H[b]))
    cuts = []
    for S in range(1024):
        if any(C & S == C for C in cuts):
            continue
        if not (reach(H, x, (FULL ^ S) | x | y) & y):
            cuts.append(S)
    assert cuts
    best = np.full(N, 31, dtype=np.int8)
    for S in cuts:
        cost = weight(S) - ((S >> a) & 1) - ((S >> b) & 1)
        np.minimum(best, cost, out=best)
    return best

def base_forest(edge_bits, edges):
    parent = list(range(20))
    def root(i):
        while parent[i] != i:
            i = parent[i]
        return i
    while edge_bits:
        bit = edge_bits & -edge_bits
        edge_bits ^= bit
        a, b = edges[bit.bit_length() - 1]
        p, q = root(a), root(10 + b)
        if p == q:
            return False
        parent[p] = q
    return True

triples = list(combinations(range(1, 10), 3))
reps = [(T, len(orbit(T))) for T in triples if T == min(orbit(T))]
assert sum(size for _, size in reps) == len(triples) == 84

stats = {k: np.zeros(5, dtype=np.int64) for k in (4, 5)}
hist = {(k, scope): np.zeros(31, dtype=np.int64)
        for k in (4, 5) for scope in ("all", "forest")}
examples = {}

for T, multiplicity in reps:
    out = [tuple(mul(i, t) for t in T) for i in range(10)]
    inc = [tuple(i for i in range(10) if j in out[i]) for j in range(10)]
    A, B = list(map(mask, out)), list(map(mask, inc))
    edges = [(i, j) for i in range(10) for j in out[i]]
    dout, din = np.stack(list(map(weight, A))), np.stack(list(map(weight, B)))
    separators = quotient_cuts(A, B)
    endpoint = [endpoint_cuts(A, a, b) for a, b in edges]

    for k in (4, 5):
        R, C = dout > k, din > k
        degree = ((dout >= k) & (din >= k) & (R | C)).all(axis=0)
        connected = np.ones(N, dtype=bool)
        for S in separators:
            connected &= weight(S) >= k
        passing = degree & connected

        # A duplicated active vertex with two expanded neighbors creates
        # a 4-cycle. Without such a vertex, expansion only duplicates
        # leaves or isolated vertices of the base heavy bipartite graph.
        possible = degree.copy()
        for i in range(10):
            neighbors = sum(W[j] * C[j] for j in out[i])
            possible &= ~((W[i] > 1) & R[i] & (neighbors >= 2))
            neighbors = sum(W[j] * R[j] for j in inc[i])
            possible &= ~((W[i] > 1) & C[i] & (neighbors >= 2))

        bits = np.zeros(N, dtype=np.uint32)
        removable = np.zeros(N, dtype=np.int8)
        for p, (a, b) in enumerate(edges):
            heavy = R[a] & C[b]
            bits |= heavy.astype(np.uint32) << p
            removable += heavy & (endpoint[p] >= k)

        forest = np.zeros(N, dtype=bool)
        patterns, inverse = np.unique(bits[possible], return_inverse=True)
        acyclic = np.array([base_forest(int(v), edges) for v in patterns], dtype=bool)
        forest[possible] = acyclic[inverse]

        stats[k] += multiplicity * np.array(
            [N, degree.sum(), forest.sum(), passing.sum(), (passing & forest).sum()],
            dtype=np.int64)
        for scope, selected in (("all", passing), ("forest", passing & forest)):
            if not selected.any():
                continue
            key = k, scope
            hist[key] += multiplicity * np.bincount(removable[selected], minlength=31)
            m = int(removable[selected].min())
            if key not in examples or m < examples[key][0]:
                idx = int(np.flatnonzero(selected & (removable == m))[0])
                cuts = [(a, b, int(endpoint[p][idx])) for p, (a, b) in enumerate(edges)
                        if R[a, idx] and C[b, idx]]
                examples[key] = (m, T, W[:, idx].tolist(), cuts)

print("Generator triples:", len(triples), "automorphism orbit sizes:", reps)
for k in (4, 5):
    print("k =", k, "[total, degree/no-(k,k), degree+forest, degree+SC, degree+forest+SC]:",
          stats[k].tolist())
    for scope in ("all", "forest"):
        key = k, scope
        print(scope, "histogram {removable heavy class pairs: labeled parameter choices}:",
              {i: int(c) for i, c in enumerate(hist[key]) if c})
        print("minimizer (minimum,T,weights,heavy endpoint cut sizes):", examples.get(key))
```
