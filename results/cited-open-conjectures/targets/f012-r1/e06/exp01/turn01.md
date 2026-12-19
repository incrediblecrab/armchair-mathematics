```python
from collections import Counter, defaultdict, deque
from functools import cache
from itertools import combinations
from math import comb, gcd
from sympy import Matrix

N = 12
orders = (1, 2, 3, 4, 6, 12)
weights = tuple(sum(N // gcd(N, k) == q for k in range(N)) for q in orders)

def oriented_cycle(vertices, shift=0):
    c = Counter()
    for x, y in zip(vertices, vertices[1:] + vertices[:1]):
        x, y = (x + shift) % N, (y + shift) % N
        c[min(x, y), max(x, y)] += 1 if x < y else -1
    return c

def square_screen(S):
    for a, b in combinations(S, 2):
        v = (0, a, (a + b) % N, b)
        assert len(set(v)) == 4
        translates = [oriented_cycle(v, k) for k in range(N)]
        total = Counter()
        for c in translates:
            total.update(c)
        assert not any(total.values())
        if b == 6:
            c, h = translates[0], translates[6]
            assert set(c) == set(h) and all(c[e] == -h[e] for e in c)
    # A connected singleton is just a consistently orientable 12-cycle;
    # neither orientation of its unique circuit has zero average.
    return len(S) >= 2

def girth(S):
    adj = [{(v + sign*s) % N for s in S for sign in (-1, 1)}
           for v in range(N)]
    best = N + 1
    for root in range(N):
        dist, parent, queue = {root: 0}, {root: -1}, deque([root])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if v not in dist:
                    dist[v], parent[v] = dist[u] + 1, u
                    queue.append(v)
                elif parent[u] != v:
                    best = min(best, dist[u] + dist[v] + 1)
    return best

@cache
def forest_h(n, multiplicities):
    # Edge multiplicities in lexicographic unordered-pair order; loops
    # cannot belong to a forest. T[U] counts trees spanning exactly U.
    adj = [[0] * n for _ in range(n)]
    for (i, j), w in zip(combinations(range(n), 2), multiplicities):
        adj[i][j] = adj[j][i] = w
    size = 1 << n
    nb = [[0] * size for _ in range(n)]
    for r in range(n):
        for U in range(1, size):
            bit = U & -U
            nb[r][U] = nb[r][U ^ bit] + adj[r][bit.bit_length()-1]
    T, F = [0] * size, [None] * size
    F[0] = [1]
    for U in range(1, size):
        root = U & -U
        r, R = root.bit_length()-1, U ^ root
        if not R:
            T[U] = 1
        else:
            # Remove the root edge leading to the branch containing
            # the least other vertex. Every tree is counted exactly once.
            anchor = R & -R
            optional = R ^ anchor
            sub = optional
            while True:
                B = sub | anchor
                T[U] += T[B] * T[U ^ B] * nb[r][B]
                if not sub:
                    break
                sub = (sub-1) & optional
        # Choose the tree component containing the root.
        p = [0] * (U.bit_count()+1)
        rest = R
        while True:
            w = T[U ^ rest]
            if w:
                for k, count in enumerate(F[rest]):
                    p[k+1] += w * count
            if not rest:
                break
            rest = (rest-1) & R
        F[U] = p
    if n > 1:
        lap = Matrix(n, n, lambda i, j: sum(adj[i]) if i == j else -adj[i][j])
        assert T[-1] == lap[:-1, :-1].det(method="domain-ge")
    f = [F[-1][n-i] for i in range(n)]
    h = [sum((-1)**(m-i) * comb(n-1-i, m-i) * f[i]
             for i in range(m+1)) for m in range(n)]
    assert sum(h) == T[-1] and min(h) >= 0
    return tuple(h)

def quotient_trace(S, q):
    # Step 6 has already been excluded. Each positive step is
    # equivariantly oriented. A stable edge support is the full preimage
    # of a quotient support; it is a forest iff that support is a forest.
    n = N // q
    edges = Counter()
    for s in S:
        for i in range(n):
            j = (i+s) % n
            edges[min(i, j), max(i, j)] += 1
    h = forest_h(n, tuple(edges[p] for p in combinations(range(n), 2)))
    # Row determinant (1-t^q)^n/(1-t); a selected edge orbit contributes
    # t^q/(1-t^q). Thus H_g=(1+...+t^(q-1)) h_quotient(t^q).
    return tuple(h[m//q] for m in range(N))

stats, by_size, hits = Counter(), defaultdict(list), []
least = None
for mask in range(1, 1 << 6):
    S = tuple(s for s in range(1, 7) if mask & (1 << (s-1)))
    if gcd(N, *S) != 1:
        continue
    stats["connected"] += 1
    if not square_screen(S):
        stats["no zero-average circuit"] += 1
        continue
    stats["zero-average circuit"] += 1
    if 6 in S:
        # The square using step 6 is itself stable under the half-turn.
        # Its one-dimensional cycle space has character -1 there.
        stats["excluded by subgroup-stable Lawrence face"] += 1
        continue
    # For every translation subgroup the graph is a free covering of
    # its quotient. A cyclic stable edge subset downstairs has a nonzero
    # invariant circulation upstairs, by lifting a quotient circulation.
    stats["passed face screen"] += 1
    H = tuple(quotient_trace(S, q) for q in orders)
    sums = tuple(sum(w*p[m] for w, p in zip(weights, H)) for m in range(N))
    assert all(x % N == 0 for x in sums)
    mult = tuple(x//N for x in sums)
    gir = girth(S)
    by_size[len(S)].append((gir, mult))
    for m in range(N):
        if H[0][m] and sums[m] == 0:
            hits.append((S, m, tuple(p[m] for p in H)))
        if m >= gir and H[0][m] > 0:
            stats["supported degrees at or above girth"] += 1
            row = (mult[m], S, m, H[0][m], tuple(p[m] for p in H))
            if least is None or row < least:
                least = row
    if S == (1, 2):
        print("S=(1,2), girth:", gir)
        for q, p in zip(orders, H):
            print("  order", q, ":", p)
        print("  trivial multiplicities:", mult)
print("order weights:", weights)
print("screen:", dict(stats))
for k, rows in sorted(by_size.items()):
    print("step count", k, "graphs", len(rows), "girths",
          dict(Counter(g for g, _ in rows)), "degreewise minimum multiplicities",
          tuple(min(p[m] for _, p in rows) for m in range(N)))
print("least multiplicity at/above girth (mult, S, m, dimension, traces):", least)
print("zero-sum hits:", hits)
```
