```python
from collections import Counter, defaultdict, deque
from functools import cache
import networkx as nx

def bits(m):
    while m:
        v = m & -m
        yield v
        m ^= v

def labels(m):
    return tuple(v.bit_length() - 1 for v in bits(m))

counts = defaultdict(Counter)
calls = Counter()
best = None

def audit(G):
    global best
    n = len(G)
    V = (1 << n) - 1
    N = {1 << i: sum(1 << j for j in G[i]) for i in G}
    clique = [True] * (V + 1)
    for c in range(1, V + 1):
        v = c & -c
        clique[c] = clique[c ^ v] and not ((c ^ v) & ~N[v])
    bags = [c for c in range(1, V + 1) if clique[c]]
    omega = max(map(int.bit_count, bags))

    def fail(reason, W, r, *data):
        raise AssertionError((reason, "edges", sorted(G.edges()), "ambient", labels(W),
                              "rank", r, "data (vertex bitmasks)", data))

    def check(W, r, P):
        seen = prev = 0
        for i, c in enumerate(P):
            if c & ~W or not clique[c] or c.bit_count() < r:
                fail("invalid bag", W, r, P)
            if i and (prev & c).bit_count() < r - 1:
                fail("insufficient overlap", W, r, P)
            if c & seen & ~prev:
                fail("bag revisit", W, r, P)
            seen |= c
            prev = c
        return seen

    @cache
    def layers(W, S):
        out = [S]
        seen = S
        while seen != W:
            near = 0
            for v in bits(out[-1]):
                near |= N[v]
            near &= W & ~seen
            if not near:
                fail("disconnected ambient graph above rank one", W, 0, S)
            out.append(near)
            seen |= near
        return tuple(out)

    @cache
    def reach(W, r, C, S):
        # Return the whole bag sequence and the particular target vertex retained.
        P = [C]
        if C & S:
            y = (C & S) & -(C & S)
        elif r == 1:
            y = S & -S
            keep = C & N[y]  # ambient edges, not edges of the rank-one skeleton
            P.append(y | keep)
            calls["rank-one jumps"] += 1
            calls["rank-one jumps retaining old neighbors"] += bool(keep)
        else:
            L = layers(W, S)
            k = next(i for i, layer in enumerate(L) if C & layer)
            y = (C & L[k]) & -(C & L[k])
            calls["reaches requiring multiple anchor phases"] += (k >= 2)
            while k:
                x = y
                Q, y = reach(W & N[x], r - 1, P[-1] ^ x, N[x] & L[k - 1])
                P.extend(b | x for b in Q[1:])
                k -= 1
        seen = check(W, r, P)
        if not (y & S & P[-1]) or any(b & S for b in P[:-1]):
            fail("not first contact", W, r, C, S, y, P)
        if seen & N[y] & ~P[-1]:
            fail("retention failure", W, r, C, S, y, P)
        return tuple(P), y

    @cache
    def finish(W, r, C, B):
        P, y = reach(W, r, C, B)
        if r == 1:
            if P[-1] != B:
                P += (B,)
        else:
            Q = finish(W & N[y], r - 1, P[-1] ^ y, B ^ y)
            P += tuple(b | y for b in Q[1:])
        if P[0] != C or P[-1] != B:
            fail("wrong endpoints", W, r, C, B, P)
        check(W, r, P)  # includes the splice at first contact with B
        return P

    def extract(r, P, facets):
        f = seen = P[0]
        path = [f]
        for c, b in zip(P, P[1:]):
            while f & ~b:
                leave = f & ~b
                pool = (c & b if leave.bit_count() > 1 else b) & ~f
                if not pool:
                    fail("no exchange available", V, r, P, path)
                add = pool & -pool
                if add & seen:
                    fail("facet revisit", V, r, P, path, add)
                g = (f ^ (leave & -leave)) | add
                if g not in facets or (g & f).bit_count() != r - 1:
                    fail("invalid dual edge", V, r, f, g, P)
                f = g
                seen |= add
                path.append(f)
        if f != P[-1] or len(path) - 1 > n - r:
            fail("extraction endpoint or length", V, r, P, path)
        return tuple(path)

    if n <= 6:
        # Rank one can have an arbitrary, even disconnected, ambient neighbor graph.
        for C in bags:
            for S in range(1, V + 1):
                reach(V, 1, C, S)
                counts[n, 1]["bag-target tests"] += 1

    for r in range(2, omega + 1):
        F = {c for c in bags if c.bit_count() == r}
        adj = {a: [b for b in F if (a & b).bit_count() == r - 1] for a in F}

        def bfs(a, allowed):
            dist = {a: 0}
            q = deque([a])
            while q:
                u = q.popleft()
                for v in adj[u]:
                    if v in allowed and v not in dist:
                        dist[v] = dist[u] + 1
                        q.append(v)
            return dist

        # All cliques through rank r are faces by construction. Test purity and
        # normality for every one of them, including the empty face.
        for s in [0] + [c for c in bags if c.bit_count() <= r]:
            star = {f for f in F if f & s == s}
            if not star or len(bfs(min(star), star)) != len(star):
                break
        else:
            stat = counts[n, r]
            stat["complexes"] += 1
            stat["nonflag"] += omega > r
            if n <= 6:
                for C in bags:
                    if C.bit_count() >= r:
                        for S in range(1, V + 1):
                            reach(V, r, C, S)
                            stat["bag-target tests"] += 1
            diam = 0
            for A in sorted(F):
                D = bfs(A, F)
                diam = max(diam, max(D.values()))
                for B in sorted(F):
                    if D[B] > n - r:
                        print("HIRSCH COUNTEREXAMPLE", n, r, "facets", list(map(labels, sorted(F))),
                              "endpoints", labels(A), labels(B), "BFS layers",
                              [[labels(f) for f in sorted(F) if D[f] == i]
                               for i in range(max(D.values()) + 1)], flush=True)
                        raise SystemExit
                    P = finish(V, r, A, B)
                    path = extract(r, P, F)
                    length = len(path) - 1
                    if length < D[B]:
                        fail("path shorter than exact BFS distance", V, r, P, path)
                    wide = any(c.bit_count() > r for c in P)
                    stat["ordered pairs"] += 1
                    stat["pairs using oversized bags"] += wide
                    stat["nong eodesic".replace(" ", "")] += length > D[B]
                    if omega > r and r >= 3 and wide:
                        score = (D[B] == n - r, D[B], length, r)
                        if best is None or score > best[0]:
                            best = (score, n, r, sorted(G.edges()), labels(A), labels(B),
                                    list(map(labels, P)), list(map(labels, path)), D[B])
            stat["Hirsch-tight complexes"] += diam == n - r
            stat["Hirsch-tight nonflag"] += diam == n - r and omega > r

for G in nx.graph_atlas_g():
    if len(G):
        audit(G)

print("NetworkX graph atlas: all unlabeled simple graphs through 7 vertices.")
for key in sorted(counts):
    print("n,d =", key, dict(counts[key]))
print("Distinct cached reach subproblems exercising special cases:", dict(calls))
print("Nonflag example (score,n,d,edges,A,B,bags,extracted facets,exact distance):", best)
```
