```python
from math import comb
from time import monotonic
import sympy as sp

def direct(q, a, b, r):
    # Hub 0, singleton 1, B-terminal 2; rim order 1,2,...,q.
    n = q + 1 + a + b
    A = [0, *range(q + 1, q + 1 + a)]
    B = [2, *range(q + 1 + a, n)]
    edges = set()
    def edge(u, v):
        edges.add(tuple(sorted((u, v))))
    for v in range(1, q + 1):
        edge(0, v)
        edge(v, v % q + 1)
    for u in A:
        for v in B:
            edge(u, v)
    for v in A + B:
        edge(1, v)
    edges -= {(0, 1), (0, 2), (1, 2)}
    edges = sorted(edges)
    all_edges = (1 << len(edges)) - 1
    full = (1 << n) - 1
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u

    # Enumerate labelled connected partitions independently of the type DP.
    inside = {}
    for S in range(1, full + 1):
        seen = todo = S & -S
        while todo:
            bit = todo & -todo
            todo ^= bit
            new = adj[bit.bit_length() - 1] & S & ~seen
            todo |= new
            seen |= new
        if seen == S:
            inside[S] = sum(1 << i for i, (u, v) in enumerate(edges)
                            if S >> u & 1 and S >> v & 1)
    assert full in inside and r <= n - 1
    flats = [(r, all_edges)]
    def partitions(S, rank, F):
        if not S:
            flats.append((rank, F))
            return
        pivot = S & -S
        T = S
        while T:
            if T & pivot and T in inside:
                h = rank + T.bit_count() - 1
                if h < r:
                    partitions(S ^ T, h, F | inside[T])
            T = (T - 1) & S
    partitions(full, 0, 0)
    flats.sort()
    R, E = zip(*flats)
    m = len(R)
    assert len(set(E)) == m
    below, above = [0] * m, [0] * m
    for v, F in enumerate(E):
        for u in range(v):
            if E[u] & F == E[u]:
                below[v] |= 1 << u
                above[u] |= 1 << v

    # Row-by-row Möbius inversion; propagate H[bottom,u] K[u,v].
    H = [[0] * max(1, h) for h in R]
    H[0][0] = 1
    for u in range(m - 1):
        mu = {u: 1}
        targets = above[u]
        while targets:
            bit = targets & -targets
            targets ^= bit
            v = bit.bit_length() - 1
            g = R[v] - R[u]
            chi = [1] + [0] * g   # reversed characteristic polynomial
            middle = above[u] & below[v]
            while middle:
                wbit = middle & -middle
                middle ^= wbit
                w = wbit.bit_length() - 1
                chi[R[w] - R[u]] += mu[w]
            chi[g] = mu[v] = -sum(chi)
            # Multiply by (-1)^g, then divide exactly by x-1.
            K = []
            prefix = 0
            for z in chi[:-1]:
                prefix += z
                K.append((-1 if g % 2 == 0 else 1) * prefix)
            assert K[-1] == (-1)**g * chi[-1]
            for i, c in enumerate(H[u]):
                for j, k in enumerate(K):
                    H[v][i+j] += c*k

    h = H[-1]
    d = r - 1
    assert h == h[::-1]
    rem, gamma = h[:], []
    for i in range(d // 2 + 1):
        c = rem[i]
        gamma.append(c)
        for j in range(d - 2*i + 1):
            rem[i+j] -= c * comb(d - 2*i, j)
    assert not any(rem)
    x = sp.Symbol("x")
    P = sp.Poly.from_list(h[::-1], x, domain=sp.QQ)
    sf = P.sqf_part()
    seq = sf.sturm()
    def variations(vals):
        s = [sp.sign(v) for v in vals if v]
        return sum(a != b for a, b in zip(s, s[1:]))
    V = (variations([f.LC()*(-1)**f.degree() for f in seq]),
         variations([f.TC() for f in seq]),
         variations([f.LC() for f in seq]))
    print("(q,a,b,r)", (q,a,b,r), "rank sizes", [R.count(i) for i in range(r+1)],
          "H ascending", h, "Gamma", gamma, "sqf degree", sf.degree(),
          "Sturm (-inf,0,+inf)", V, flush=True)
    return tuple(gamma)

for args, expected in [
    ((4,1,2,7), (142,7839,31915,8638)),
    ((4,1,3,7), None),
    ((4,3,1,7), None),
    ((6,1,1,7), (481,29291,124500,34479)),
]:
    g = direct(*args)
    assert expected is None or g == expected
```
