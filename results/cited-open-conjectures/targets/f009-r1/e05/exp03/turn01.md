```python
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import gcd, isqrt

import networkx as nx
import sympy as sp


def cycles(p):
    seen = set()
    for i in range(len(p)):
        if i not in seen:
            j, length = i, 0
            while j not in seen:
                seen.add(j)
                j, length = p[j], length + 1
            yield length


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def scan(n, S, labeled):
    edges = [(i, n+j) for i in range(n) for j in range(n) if (j-i) % n in S]
    ei = {e: i for i, e in enumerate(edges)}
    graph = nx.Graph(edges)
    assert nx.is_connected(graph)
    aut = sorted(tuple(a[i] for i in range(2*n))
                 for a in nx.isomorphism.GraphMatcher(graph, graph).isomorphisms_iter())
    identity = tuple(range(2*n))
    assert aut[0] == identity
    ep = {g: tuple(ei[tuple(sorted((g[i], g[j])))] for i, j in edges) for g in aut}

    match = [p for p in permutations(range(n)) if all((i, n+p[i]) in ei for i in range(n))]
    ids = [tuple(ei[i, n+p[i]] for i in range(n)) for p in match]
    masks = [sum(1 << e for e in row) for row in ids]
    mi = {v: i for i, v in enumerate(masks)}
    act = {g: tuple(mi[sum(1 << ep[g][e] for e in row)] for row in ids) for g in aut}
    fix = {g: sum(1 << i for i, j in enumerate(act[g]) if i == j) for g in aut}

    # Base four, with no carry through degree three. Hall decomposition
    # makes the distinct sums exactly the integer common-sum weightings.
    packed = [sum(1 << (2*e) for e in row) for row in ids]
    pts = [{0}]
    for m in range(1, 4):
        pts.append({x+y for x in pts[-1] for y in packed})

    @cache
    def data(g):
        tests = {}
        for i, j in enumerate(ep[g]):
            if i != j:
                delta = 2*abs(j-i)
                tests[delta] = tests.get(delta, 0) | (3 << (2*min(i, j)))
        tests = tuple(tests.items())
        L = tuple(len(A) if not tests else
                  sum(all(not ((x ^ (x >> d)) & mask) for d, mask in tests) for x in A)
                  for A in pts)
        assert L[1] == fix[g].bit_count()
        D = [1, 0, 0, 0]

        def multiply(j, c):
            for i in range(3, j-1, -1):
                D[i] -= c*D[i-j]

        multiply(1, 1)
        multiply(1, 1 if g[0] < n else -1)
        for j in cycles(ep[g]):
            multiply(j, 1)
        for j in cycles(g):
            for i in range(j, 4):
                D[i] += D[i-j]
        phi = tuple(sum(D[j]*L[i-j] for j in range(i+1)) for i in range(4))
        return L, tuple(D), phi

    s = (n-1)*(len(S)-2)
    degrees = tuple(range(2, s//2+1))
    print("\nGRAPH", n, S, "labeled shift sets", labeled, "|Aut|", len(aut),
          "L(0..3)", data(identity)[0], "phi(0..3) dimensions", data(identity)[2],
          "palindromic degree if polynomial", s, flush=True)

    root = (1 << len(match))-1
    containing = [sum(1 << i for i, mask in enumerate(masks) if mask >> e & 1)
                  for e in range(len(edges))]
    cuts = {root & ~z for z in containing}
    facets = sorted((F for F in cuts if F and not any(F != T and F & T == F for T in cuts)),
                    key=lambda F: (-F.bit_count(), F))

    @cache
    def other_faces():
        seen, stack = {root}, [root]
        while stack:
            F = stack.pop()
            for z in containing:
                T = F & ~z
                if T.bit_count() >= 3 and T not in seen:
                    seen.add(T)
                    stack.append(T)
        return sorted(seen.difference(facets, {root}), key=lambda F: (F.bit_count(), F))

    def obstruction(H):
        def fails(F):
            witnesses = F
            for g in H:
                if witnesses & ~fix[g] and all(F >> act[g][i] & 1 for i in bits(F)):
                    witnesses &= fix[g]
                    if not witnesses:
                        return True
            return False

        assert not fails(root)
        for F in facets:
            if F.bit_count() >= 3 and fails(F):
                return "facet", F
        for F in other_faces():
            if fails(F):
                return "lower", F
        return "valid", 0

    remaining = set(range(len(match)))
    while remaining:
        r = min(remaining)
        orbit = {act[g][r] for g in aut}
        remaining -= orbit
        K = [g for g in aut if act[g][r] == r]
        assert len(K)*len(orbit) == len(aut)
        index = {g: i for i, g in enumerate(K)}
        N = len(K)
        T = [[index[tuple(a[j] for j in b)] for b in K] for a in K]
        inv = [row.index(0) for row in T]
        full = frozenset(range(N))

        def profile(H):
            H = sorted(H)
            h = len(H)
            todo = set(H)
            classes = []
            while todo:
                a = min(todo)
                C = sorted({T[T[b][a]][inv[b]] for b in H})
                classes.append(C)
                todo.difference_update(C)
            comm = Counter(T[T[T[a][b]][inv[a]]][inv[b]] for a in H for b in H)
            profiles = {}
            for i in degrees:
                f = {a: data(K[a])[2][i] for a in H}
                B = 2*h*max(map(abs, f.values())) + 1
                # On an irrep of dimension d and multiplicity m in f, the
                # commutator sum acts by (h/d)^2, and sum f(g)g by (h/d)m.
                # On the center we see each complex irrep exactly once.
                v = {a: B*comm[a]+f[a] for a in H}
                Z = sp.Matrix([[sum(v[T[C[0]][inv[y]]] for y in E) for E in classes]
                               for C in classes])
                roots = Z.charpoly().as_poly().ground_roots()
                assert sum(roots.values()) == len(classes)
                counts = Counter()
                for z, count in roots.items():
                    z = int(z)
                    square = (z+B//2)//B
                    u = isqrt(square)
                    assert u*u == square and h % u == 0 and (z-B*square) % u == 0
                    counts[h//u, (z-B*square)//u] += int(count)
                assert sum(d*d*c for (d, m), c in counts.items()) == h
                assert sum(d*m*c for (d, m), c in counts.items()) == f[0]
                profiles[i] = counts
            return profiles, classes

        def effective(profiles):
            return all(m >= 0 for counts in profiles.values() for d, m in counts)

        def closure(gens):
            found, stack = {0}, [0]
            while stack:
                a = stack.pop()
                for b in gens:
                    x = T[a][b]
                    if x not in found:
                        found.add(x)
                        stack.append(x)
            return frozenset(found)

        def subgroups():
            trivial = frozenset({0})
            found, stack = {trivial}, [trivial]
            while stack:
                H = stack.pop()
                for a in full-H:
                    J = closure((*H, a))
                    if J not in found:
                        found.add(J)
                        stack.append(J)
            return sorted(found, key=lambda H: (-len(H), sorted(H)))

        prof, classes = profile(full)
        print(" MATCH", match[r], "orbit", len(orbit), "|K|", N,
              "degree:(minimum,number zero,number negative)",
              {i: (min(m for d, m in C), sum(c for (d, m), c in C.items() if m == 0),
                   sum(c for (d, m), c in C.items() if m < 0)) for i, C in prof.items()},
              flush=True)
        if n == 4 or not effective(prof):
            print("  (irrep dimension,multiplicity):frequency",
                  {i: dict(sorted(C.items())) for i, C in prof.items()}, flush=True)
        if effective(prof):
            continue

        good, stats, examples = [], Counter(), {}
        for H in subgroups():
            if any(H <= J for J in good):
                stats["effective by restriction"] += 1
                continue
            pr, cl = (prof, classes) if H == full else profile(H)
            if effective(pr):
                stats["effective directly"] += 1
                good.append(H)
                continue
            stage, F = obstruction([K[a] for a in sorted(H)])
            stats["negative; "+stage] += 1
            if F:
                support = tuple(edges[e] for e in range(len(edges)) if F & containing[e])
                dim = len(support)-2*n+nx.number_connected_components(nx.Graph(support))
                examples.setdefault(stage, (len(H), dim, support, tuple(match[i] for i in bits(F)),
                                              {i: dict(C) for i, C in pr.items()}))
            else:
                gens, generated = [], frozenset({0})
                for a in sorted(H):
                    if a not in generated:
                        gens.append(a)
                        generated = closure(gens)
                print("  COUNTEREXAMPLE", n, S, "generators on L=0..n-1,R=n..2n-1",
                      [K[a] for a in gens], "profiles", pr,
                      "number of tested faces", 1+len(other_faces())+
                      sum(F.bit_count() >= 3 for F in facets), flush=True)
                for C in cl:
                    print("   class", len(C), K[C[0]], "L,D,phi", data(K[C[0]]), flush=True)
        print("  SUBGROUPS", dict(stats), "first obstruction per stage", examples, flush=True)


scan(4, tuple(range(4)), 1)
for n in (5, 6, 7):
    unseen = set(combinations(range(n), 3))
    while unseen:
        S = min(unseen)
        orbit = {tuple(sorted((a*x+b) % n for x in S))
                 for a in range(1, n) if gcd(n, a) == 1 for b in range(n)}
        unseen -= orbit
        if gcd(n, *(x-S[0] for x in S)) == 1:
            scan(n, S, len(orbit))
        else:
            print("DISCONNECTED", n, S, "labeled shift sets", len(orbit))
print("DONE", flush=True)
```
