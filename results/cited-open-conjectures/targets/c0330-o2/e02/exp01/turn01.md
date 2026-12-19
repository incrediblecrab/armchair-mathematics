```python
from itertools import combinations
from collections import Counter
from functools import lru_cache
import networkx as nx

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def link(A, i, j):
    A[i] |= 1 << j
    A[j] |= 1 << i

def common(A, C):
    m = (1 << len(A)) - 1
    for i in C:
        m &= A[i]
    return m

def witness(A):
    def extend(path, unused):
        if len(path) == 6:
            return path
        for z in bits(A[path[-1]] & unused):
            p = extend(path + (z,), unused ^ (1 << z))
            if p is not None:
                return p
    for C in combinations((i for i, a in enumerate(A) if a.bit_count() >= 9), 4):
        if not all(A[i] >> j & 1 for i, j in combinations(C, 2)):
            continue
        W = common(A, C)
        if W.bit_count() >= 6:
            for z in bits(W):
                p = extend((z,), W ^ (1 << z))
                if p is not None:
                    return C, p

def additions(A):
    cert = {}
    for i, j in combinations(range(14), 2):
        if not (A[i] >> j & 1):
            link(A, i, j)
            cert[i, j] = witness(A)
            A[i] ^= 1 << j
            A[j] ^= 1 << i
    return cert

control = [0] * 14
for i, j in combinations(range(14), 2):
    if i < 4:
        link(control, i, j)
for i in range(3):
    link(control, 4, 5+i)
    link(control, 5+i, 8+2*i)
    link(control, 5+i, 9+2*i)
cc = additions(control)
assert witness(control) is None and len(cc) == 36 and all(cc.values())
print("55-edge control: target-free, certified additions", len(cc), flush=True)

def experiment(d):
    # v=0, N(v)=1,...,d, U=the remaining h vertices.
    h, off = 13-d, 1+d
    Y = [sum(1 << s for s in range(1 << h) if s >> i & 1) for i in range(h)]
    LE = [sum(1 << s for s in range(1 << h) if s.bit_count() <= k)
          for k in range(h+1)]
    counts, by_size, pass_hist = Counter(), Counter(), Counter()
    budget_hist = Counter()

    def process(H, rows, cliques, cap):
        A = [0]*14
        for i in range(d):
            link(A, 0, 1+i)
        for i, j in H.edges():
            link(A, i+1, j+1)
        for u, t in enumerate(rows):
            for i in bits(t):
                link(A, off+u, i+1)
        for i, j in combinations(range(off, 14), 2):
            link(A, i, j)
        eligible = []
        lower = []
        for t in rows:
            choices = []
            for q in cliques:
                if t & q == q:
                    C = tuple(i+1 for i in bits(q))
                    if common(A, C).bit_count() >= 6:
                        choices.append(C)
            eligible.append(choices)
            # If vu cannot be a path edge, u must be a center in G+vu.
            lower.append(max(0, (d if choices else 8) - t.bit_count()))
        if sum(lower) > 2*cap:
            return
        counts["root-degree feasible profiles"] += 1

        @lru_cache(None)
        def has4(m):
            while m.bit_count() >= 4:
                b = m & -m
                m ^= b
                n = m & A[b.bit_length()-1]
                while n.bit_count() >= 3:
                    c = n & -n
                    n ^= c
                    p = n & A[c.bit_length()-1]
                    if any(A[z] & p for z in bits(p)):
                        return True
            return False

        for i, j in combinations(range(off), 2):
            if not (A[i] >> j & 1) and not has4(A[i] & A[j]):
                return
        D = []
        for i, t in enumerate(rows):
            u = off+i
            allowed = 0
            for s in range(1 << h):
                k = s.bit_count()
                if s >> i & 1 or not lower[i] <= k <= 2*cap-sum(lower)+lower[i]:
                    continue
                if k + t.bit_count() > 12:
                    continue
                n = (t << 1) | (s << off)
                # The optimistic graph has every other undetermined U-edge.
                if all(has4(n & A[j]) for j in range(14)
                       if j != u and not (n >> j & 1)):
                    allowed |= 1 << s
            if not allowed:
                return
            D.append(allowed)

        def propagate(D):
            D = D[:]
            while all(D):
                old = D[:]
                lo = [next(k for k in range(h+1) if z & LE[k]) for z in D]
                spare = 2*cap-sum(lo)
                if spare < 0:
                    return
                for i in range(h):
                    D[i] &= LE[min(h, lo[i]+spare)]
                    if not D[i]:
                        return
                    for j in range(h):
                        if j == i:
                            continue
                        if not (D[i] & Y[j]):
                            D[j] &= ~Y[i]
                        elif not (D[i] & ~Y[j]):
                            D[j] &= Y[i]
                if old == D:
                    return D

        D = propagate(D)
        if D is None:
            return
        counts["row-domain feasible profiles"] += 1
        # Some u in U has degree <=7. Check this bound profile by profile
        # rather than assuming it when deciding which root edges to enumerate.
        assert sum(t.bit_count() for t in rows) + 2*cap < 8*h
        low = [LE[7-t.bit_count()] for t in rows]
        forced = [i for i in range(h) if not (D[i] & ~low[i])]
        if forced:
            roots = [min(forced, key=lambda i: D[i].bit_count())]
        else:
            roots = [i for i in range(h) if rows.index(rows[i]) == i and D[i] & low[i]]

        tested = set()
        for r in roots:
            domains = D[:]
            domains[r] &= low[r]
            domains = propagate(domains)
            if domains is None:
                continue
            u = off+r
            top = A[:]
            for i, j in combinations(range(h), 2):
                if not (domains[i] & Y[j]):
                    top[off+i] ^= 1 << (off+j)
                    top[off+j] ^= 1 << (off+i)
            # Enumerate rooted witnesses once per distinct set of forced U-edges.
            # Both endpoints have degree <=8 after addition, so neither is a center.
            templates = {}
            def edgebit(i, j):
                if min(i, j) < off:
                    return 0
                a, b = sorted((i-off, j-off))
                return 1 << (a*h+b)
            for C in eligible[r]:
                W = common(top, C) & ~((1 << u) | 1)
                def right(P, left, R):
                    if R.bit_count() > cap:
                        return
                    if len(P) == 6:
                        templates.setdefault(R, (C, P))
                        return
                    for z in bits(top[P[-1]] & left):
                        right(P+(z,), left ^ (1 << z), R | edgebit(P[-1], z))
                def both(P, left, R):
                    if R.bit_count() > cap:
                        return
                    right(P, left, R)
                    if len(P) < 6:
                        for z in bits(top[P[0]] & left):
                            both((z,)+P, left ^ (1 << z), R | edgebit(z, P[0]))
                both((0, u), W, 0)
            counts["root templates"] += len(templates)

            def finish(F, root_cert):
                F = propagate(F)
                if F is None:
                    return
                choices = [i for i in range(h) if F[i].bit_count() > 1]
                if choices:
                    i = min(choices, key=lambda j: F[j].bit_count())
                    for s in bits(F[i]):
                        T = F[:]
                        T[i] = 1 << s
                        finish(T, root_cert)
                    return
                S = tuple(z.bit_length()-1 for z in F)
                if S in tested:
                    return
                tested.add(S)
                G = A[:]
                for i in range(h):
                    G[off+i] = (rows[i] << 1) | (S[i] << off)
                m = sum(z.bit_count() for z in G)//2
                assert m <= 54 and min(z.bit_count() for z in G) == d
                C, P = root_cert
                I = sum(1 << z for z in C+P)
                O = ((1 << 14)-1) ^ I
                ei = sum((G[z] & I).bit_count() for z in bits(I))//2
                eo = sum((G[z] & O).bit_count() for z in bits(O))//2
                x, excess, holes = ei-34, sum(G[z].bit_count()-d for z in bits(O)), 6-eo
                assert min(x, excess, holes) >= 0 and x+excess+holes == m-28-4*d
                budget_hist[x, excess, holes] += 1
                counts["distinct rooted completions within profiles"] += 1
                if witness(G) is not None:
                    return
                counts["target-free"] += 1
                by_size[m] += 1
                cert = additions(G)
                assert cert[0, u] is not None
                passed = sum(val is not None for val in cert.values())
                pass_hist[m, passed] += 1
                if passed == len(cert):
                    counts["saturated"] += 1
                    print("COUNTEREXAMPLE", "edges",
                          [(i,j) for i,j in combinations(range(14),2) if G[i] >> j & 1],
                          "certificates", cert, flush=True)

            for R, cp in templates.items():
                F = domains[:]
                for b in bits(R):
                    i, j = divmod(b, h)
                    F[i] &= Y[j]
                    F[j] &= Y[i]
                if all(F):
                    finish(F, cp)

    for H in nx.graph_atlas_g():
        if len(H) != d:
            continue
        en = H.number_of_edges()
        extra = 108-2*d-2*en-(d+4)*h
        if extra < 0:
            continue
        cliques = [sum(1 << i for i in c) for c in combinations(range(d), 4)
                   if all(H.has_edge(i, j) for i,j in combinations(c, 2))]
        if not cliques:
            continue
        types = [t for t in range(1 << d) if any(t & q == q for q in cliques)]
        if any(H.degree(i) == d-1 and all(t >> i & 1 for t in types) for i in range(d)):
            continue
        perms = [[sum(1 << p[i] for i in bits(t)) for t in range(1 << d)]
                 for p in nx.algorithms.isomorphism.GraphMatcher(H,H).isomorphisms_iter()]
        seen = set()
        def profiles(prefix, first, left):
            if len(prefix) < h:
                for j in range(first, len(types)):
                    t = types[j]
                    cost = t.bit_count()-4
                    if cost <= left:
                        profiles(prefix+(t,), j, left-cost)
                return
            if prefix in seen or any(not d <= 1+H.degree(i)+sum(t >> i & 1 for t in prefix) <= 12
                                     for i in range(d)):
                return
            seen.update(tuple(sorted(p[t] for t in prefix)) for p in perms)
            counts["cut profile orbits"] += 1
            process(H, prefix, cliques, 54-d-en-sum(t.bit_count() for t in prefix))
        profiles((), 0, extra)
    print("delta", d, "counts", dict(counts), "saturated", counts["saturated"],
          "target-free by size", sorted(by_size.items()),
          "addition pass histogram (edges, passes):multiplicity", sorted(pass_hist.items()),
          "root budgets (chords, degree excess, outside holes):multiplicity",
          sorted(budget_hist.items()), flush=True)

print("delta >=7 impossible: root identity gives at least", 28+4*7, "edges", flush=True)
for delta in (5, 6):
    experiment(delta)
```
