```python
import math
import random
from collections import Counter
import networkx as nx

S = 1 << 64

def search(r, t):
    q, n, k = 2*r, 2*r+t, t//2-1
    rng = random.Random(643000 + 100*r + t)
    X = [q+2*i for i in range(k)] + [n-2, n-1]
    Y = [q+2*i+1 for i in range(k)]
    A = list(range(0, q, 2)) + X
    B = list(range(1, q, 2)) + Y
    aset = set(A)
    def edge(u, v):
        return (u, v) if u in aset else (v, u)

    cycle = {edge(i, (i+1) % q) for i in range(q)}
    mutable = [(u, v) for u in A for v in B if max(u, v) >= q-1]
    allowed = set(mutable)
    floor64 = [0] + [math.isqrt(S*S//p) for p in range(1, n*n+1)]
    L = math.lcm(*range(1, n+1))

    def measure(G):
        # A radius-floor violation needs only one BFS witness.
        deg = dict(G.degree())
        rad = n
        for u in sorted(G, key=deg.get, reverse=True):
            distances = nx.single_source_shortest_path_length(G, u)
            assert len(distances) == n
            ecc = max(distances.values())
            if ecc < r:
                return None
            rad = min(rad, ecc)
        h = Counter(tuple(sorted((deg[u], deg[v]))) for u in A for v in G[u])
        lo = sum(m*floor64[i*j] for (i, j), m in h.items()) - S*rad
        return lo, rad, h

    def compare(x, y):
        # Each lower endpoint misses the true scaled gap by less than n².
        d = x[0] - y[0]
        if abs(d) > n*n:
            return 1 if d > 0 else -1
        if x[1:] == y[1:]:
            return 0
        # Resolve overlapping intervals exactly, including algebraic ties.
        c = Counter()
        for (_, rad, h), sign in ((x, 1), (y, -1)):
            c[1] -= sign*rad*L
            for (i, j), m in h.items():
                p = i*j
                a = next(a for a in range(math.isqrt(p), 0, -1) if p % (a*a) == 0)
                c[p//(a*a)] += sign*m*(L//a)
        if not any(c.values()):
            return 0
        b = 64
        while True:
            z = 1 << (2*b)
            lo = hi = 0
            for p, m in c.items():
                f = math.isqrt(z//p)
                g = f + (p*f*f != z)
                lo += min(m*f, m*g)
                hi += max(m*f, m*g)
            if lo > 0 or hi < 0:
                return 1 if lo > 0 else -1
            b *= 2

    best = best_edges = None
    feasible = accepted = trials = 0
    sample_floor = None

    def record(G, score):
        nonlocal best, best_edges, sample_floor
        sample_floor = score[0] if sample_floor is None else min(sample_floor, score[0])
        if best is None or compare(score, best) < 0:
            best = score
            best_edges = sorted(tuple(sorted(e)) for e in G.edges())

    for restart in range(5):
        original = set(cycle)
        roots = {}
        for vs, parity in ((X, 0), (Y, 1)):
            for u in vs:
                if restart in (1, 4):
                    w = (r if u in X[-2:] else 0) if parity == 0 else q-1
                elif restart == 2:
                    w = (2*rng.randrange(3) + parity) % q
                else:
                    w = 2*rng.randrange(r) + parity
                roots[u] = w
                original.update(edge(u, (w+s) % q) for s in (-1, 1))
        G = nx.Graph()
        G.add_nodes_from(range(n))
        G.add_edges_from(sorted(original))
        movable = original & allowed
        cur = measure(G)
        assert cur is not None and nx.is_biconnected(G)
        record(G, cur)

        guide = []
        if restart in (1, 4):
            # Grow the return side of the protected path by legal single
            # toggles, so the search also visits radii strictly above r.
            chain = [0]
            for y, x in zip(Y, X):
                chain.extend((y, x))
            chain.append(q-1)
            target = cycle - {edge(0, q-1)}
            target.update(edge(u, v) for u, v in zip(chain, chain[1:]))
            target.update(edge(x, (roots[x]+s) % q) for x in X[-2:] for s in (-1, 1))
            assert (target ^ original) <= allowed
            guide = [([], [e]) for e in sorted(target-original)]
            guide += [([e], []) for e in sorted(original-target)]

        def proposal():
            e = rng.choice(sorted(movable))
            a, b = e
            p = rng.random()
            if p < .16:
                return [e], []
            if p < .35:
                c, d = rng.choice(sorted(movable))
                ins = [(a, d), (c, b)]
                if a != c and b != d and all(f in allowed-movable for f in ins):
                    return [e, (c, d)], ins
            elif p < .80:
                u, v = (a, b) if rng.random() < .5 else (b, a)
                if rng.random() < .75:
                    w = rng.choice(tuple(G[v]))
                    z = rng.choice(tuple(G[w]))
                else:
                    z = rng.choice(B if u in aset else A)
                f = edge(u, z)
                if f in allowed and f not in movable:
                    return ([e] if rng.random() < .60 else []), [f]
            f = rng.choice(mutable)
            return ([f], []) if f in movable else ([], [f])

        for step in range(2000):
            forced = step < len(guide)
            rem, ins = guide[step] if forced else proposal()
            trials += 1
            G.remove_edges_from(rem)
            G.add_edges_from(ins)
            valid = not rem or (
                all(G.degree(u) >= 2 for e in rem for u in e)
                and nx.is_biconnected(G)
            )
            score = measure(G) if valid else None
            if forced:
                assert score is not None
            if score is not None:
                feasible += 1
                record(G, score)
                temp = .008 + .18*(1 - (step % 500)/500)**2
                delta = (score[0] - cur[0])/S
                if forced or delta <= 0 or rng.random() < math.exp(-delta/temp):
                    accepted += 1
                    cur = score
                    movable.difference_update(rem)
                    movable.update(ins)
                    continue
            G.remove_edges_from(ins)
            G.add_edges_from(rem)

    H = nx.Graph()
    H.add_nodes_from(range(n))
    H.add_edges_from(best_edges)
    ecc = nx.eccentricity(H)
    assert trials == 10000 and nx.is_biconnected(H) and nx.is_bipartite(H)
    assert all((u in aset) != (v in aset) for u, v in best_edges)
    assert {(u, v) for u, v in best_edges if v < q-1} == {(i, i+1) for i in range(q-2)}
    assert measure(H) == best and min(ecc.values()) == best[1]
    lo, rad, h = best
    print((r, t), "trials/feasible/accepted", (trials, feasible, accepted),
          "rad", rad, "gap approx", round(lo/S, 12), "h", sorted(h.items()),
          "all feasible gaps >= ", f"{sample_floor}/{S}", flush=True)
    if compare(best, (0, 0, Counter())) < 0:
        b = 1
        while True:
            z = 1 << (2*b)
            upper = 0
            for (i, j), m in h.items():
                f = math.isqrt(z//(i*j))
                upper += m*(f + (i*j*f*f != z))
            if upper < rad*(1 << b):
                break
            b += 1
        print("HIT", "edges", best_edges, "ecc by vertex", [ecc[u] for u in range(n)],
              "certificate (b, upper, rhs)", (b, upper, rad*(1 << b)), flush=True)

for r in (8, 12, 20):
    for t in (4, 8, 12):
        search(r, t)
```
