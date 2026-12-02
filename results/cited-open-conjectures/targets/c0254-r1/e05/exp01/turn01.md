```python
from itertools import combinations
from collections import Counter
import networkx as nx

# Cap labels: 0,1,2 and 3,4,5 are the two parts; 6 subdivides edge 0--3.
L = [(u, v) for u in range(3) for v in range(3, 6) if (u, v) != (0, 3)]
L += [(0, 6), (6, 3)]
cap = {}
for parent in (0, 1):
    cap[parent] = []
    for z in range(128):
        c = [(z >> i) & 1 for i in range(7)] + [parent]
        same = [0] * 8
        for u, v in L + [(6, 7)]:
            if c[u] == c[v]:
                same[u] += 1
                same[v] += 1
        if max(same[:7]) <= 1:
            cap[parent].append(c[:7])
    profile = Counter((c[6], 2 * sum(c) - 7) for c in cap[parent])
    print("cap: parent black bit", parent, "(port black bit,D): multiplicity", dict(profile))
    assert profile == {(1-parent, 1-2*parent): 2}

def cores(n):
    if n == 2:
        yield [(0, 1)] * 3
        return
    # In a larger connected loopless cubic core there is no triple edge.
    # Its simple support has degrees 2,3; doubled edges perfectly match its degree-2 vertices.
    def matchings(g, rest):
        if not rest:
            yield []
            return
        u = min(rest)
        for v in sorted(rest.intersection(g[u])):
            for tail in matchings(g, rest - {u, v}):
                yield [(u, v)] + tail
    eq = nx.algorithms.isomorphism.categorical_edge_match("w", 1)
    for g in nx.graph_atlas_g():
        if len(g) != n or not nx.is_connected(g) or not all(d in (2, 3) for _, d in g.degree()):
            continue
        seen = []
        for extra in matchings(g, {v for v, d in g.degree() if d == 2}):
            h = g.copy()
            for u, v in extra:
                h[u][v]["w"] = 2
            if any(nx.is_isomorphic(h, p, edge_match=eq) for p in seen):
                continue
            seen.append(h)
            yield sorted(tuple(sorted(e)) for e in list(g.edges()) + extra)

def extension(E, F, z):
    c = lambda v: (z >> v) & 1
    occupied, need, mid = set(), [], {}
    for i, (u, v) in enumerate(E):
        if F >> i & 1:
            if c(u) == c(v):
                mid[i] = 1 - c(u)
            else:
                need.append(i)
        elif c(u) == c(v):
            if u in occupied or v in occupied:
                return None
            occupied.update((u, v))
    owner = {}
    def place(i, seen):
        for v in E[i]:
            if v in occupied or v in seen:
                continue
            seen.add(v)
            if v not in owner or place(owner[v], seen):
                owner[v] = i
                return True
        return False
    if not all(place(i, set()) for i in need):
        return None
    mid.update((i, c(v)) for v, i in owner.items())
    return mid

def expanded(n, E, F):
    edges, starts, N = [], {}, n
    for i, (u, v) in enumerate(E):
        if not (F >> i & 1):
            edges.append((u, v))
            continue
        starts[i] = N
        edges.extend([(u, N), (v, N), (N, N+7)])
        edges.extend((N+1+a, N+1+b) for a, b in L)
        N += 8
    return N, edges, starts

def check_witness(n, E, F, z, d):
    mid = extension(E, F, z)
    assert mid is not None
    N, edges, starts = expanded(n, E, F)
    c = [(z >> i) & 1 for i in range(n)]
    for i, start in starts.items():
        assert start == len(c)
        c.extend([mid[i]] + cap[mid[i]][0])
    assert len(c) == N and 2*sum(c)-N == d
    assert len(set(tuple(sorted(e)) for e in edges)) == len(edges)
    deg, same = [0]*N, [0]*N
    for u, v in edges:
        assert u != v
        deg[u] += 1
        deg[v] += 1
        if c[u] == c[v]:
            same[u] += 1
            same[v] += 1
    assert min(deg) == max(deg) == 3 and max(same) <= 1

def search(n, E):
    m = len(E)
    valid = {f for f in range(1 << m)
             if len({e for i, e in enumerate(E) if not (f >> i & 1)}) == m-f.bit_count()}
    supports = {}
    for d in (0, 2):
        colorings = []
        for B in combinations(range(n), (n+d)//2):
            if d == 0 and 0 not in B:
                continue
            z = sum(1 << v for v in B)
            mono = sum(1 << i for i,(u,v) in enumerate(E) if ((z >> u) ^ (z >> v)) & 1 == 0)
            colorings.append((z, mono))
        todo, yes = valid.copy(), set()
        while todo:
            f = min(todo)
            for z, mono in colorings:
                if extension(E, f, z) is None:
                    continue
                # A hard edge is an unsubdivided mono edge or a subdivided bi edge.
                hard = f ^ mono
                for i in range(m):
                    h = hard | (1 << i)
                    if h != hard and extension(E, h ^ mono, z) is not None:
                        hard = h
                cube = {g for g in todo if ((g ^ mono) & ~hard) == 0}
                assert f in cube
                for g in cube:
                    check_witness(n, E, g, z, d)
                yes.update(cube)
                todo.difference_update(cube)
                break
            else:
                todo.remove(f)
        supports[d] = yes
    A, B = supports[0], supports[2]
    bad = valid - (A | B)
    if bad:
        f = min(bad)
        N, edges, _ = expanded(n, E, f)
        print("CANDIDATE:", n, E, f, "expanded:", N, edges, flush=True)
    return (len(valid), len(A-B), len(B-A), len(A & B), len(bad))

total = [0]*5
runs = 0
print("columns: legal labeled masks, only D=0, only |D|=2, both, neither")
for n in (2, 4, 6):
    for E in cores(n):
        row = search(n, E)
        runs += 1
        total = [a+b for a,b in zip(total, row)]
        print("run", runs, "n", n, "core", E, "counts", row, flush=True)
print("completed core searches", runs, "totals", total)
```
