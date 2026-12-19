```python
from collections import Counter, deque
from itertools import product
from random import Random
from time import monotonic
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22

def edge(u, v):
    return (u, v) if u < v else (v, u)

def host(m):
    n = 4*m + 2
    E = set()
    for i in range(m):
        j = (i+1) % m
        e = 3*m+i                         # midpoint of rim edge i,j
        E.update([edge(i, e), edge(j, e)])
        for p in (1, 2):                  # upper/lower spoke midpoints
            u, v, pole = p*m+i, p*m+j, 4*m+p-1
            E.update(edge(a, b) for a, b in
                     [(u, pole), (u, i), (u, v), (u, e), (v, e)])
    G = nx.Graph()
    G.add_nodes_from(range(n))
    G.add_edges_from(E)
    assert len(E) == 12*m and nx.check_planarity(G)[0]
    return n, E, G

def transform(v, m, shift, sign=1, flip=0):
    if v >= 4*m:
        return 4*m + ((v-4*m) ^ flip)
    p, i = divmod(v, m)
    j = (sign*i + shift - int(p == 3 and sign == -1)) % m
    if flip and p in (1, 2):
        p = 3-p
    return p*m+j

def maximum_independent(adj, target=None):
    # Greedy clique partitions bound the size of an independent extension.
    # With a target, return any qualifying set, or None after exhaustive search.
    n = len(adj)
    best, size = None, 0 if target is None else target-1
    def visit(P, S, k):
        nonlocal best, size
        if k > size:
            best, size = S, k
            if target is not None:
                return True
        if k + P.bit_count() <= size:
            return False
        order, bounds, left, c = [], [], P, 0
        while left:
            c += 1
            avail = left
            while avail:
                b = avail & -avail
                v = b.bit_length()-1
                left ^= b
                avail &= left & adj[v]
                order.append((v, b))
                bounds.append(c)
        for h in range(len(order)-1, -1, -1):
            if k + bounds[h] <= size:
                break
            v, b = order[h]
            P ^= b
            if visit(P & ~adj[v], S | b, k+1):
                return True
        return False
    visit((1 << n)-1, 0, 0)
    return best

def odd_girth(n, kept):
    A = [[] for _ in range(n)]
    for u, v in kept:
        A[u].append(v)
        A[v].append(u)
    best = float("inf")
    for s in range(n):
        d = [-1]*(2*n)
        d[2*s] = 0
        Q = deque([2*s])
        while Q:
            x = Q.popleft()
            if x == 2*s+1:
                best = min(best, d[x])
                break
            for v in A[x//2]:
                y = 2*v + (1-(x & 1))
                if d[y] == -1:
                    d[y] = d[x]+1
                    Q.append(y)
    return best

def run(m, seconds):
    start = monotonic()
    rng = Random(400+m)
    n, E, G = host(m)
    t = (2*n+4)//5
    d = m//3
    orbits, eid = [], {}
    for u, v in sorted(E):
        if (u, v) in eid:
            continue
        O = sorted({edge(transform(u,m,a*d), transform(v,m,a*d))
                    for a in range(3)})
        assert len(O) == 3 and all(e in E and e not in eid for e in O)
        orbits.append(O)
        for e in O:
            eid[e] = len(orbits)
    q = len(orbits)
    assert len(eid) == 12*m and q == 4*m

    clauses, cycles = set(), Counter()
    def walk(path):
        u, s = path[-1], path[0]
        if len(path) in (3,5) and G.has_edge(u,s) and path[1] < u:
            cycles[len(path)] += 1
            pairs = zip(path, path[1:]+[s])
            clauses.add(tuple(sorted({-eid[edge(a,b)] for a,b in pairs})))
        if len(path) < 5:
            for v in G[u]:
                if v > s and v not in path:
                    walk(path+[v])
    for s in range(n):
        walk([s])

    perms = set()
    for a, sign, flip in product(range(d), (1,-1), (0,1)):
        perm = [0]
        for O in orbits:
            ids = {eid[edge(transform(u,m,a,sign,flip),
                            transform(v,m,a,sign,flip))] for u,v in O}
            assert len(ids) == 1
            perm.append(ids.pop())
        perms.add(tuple(perm))

    # Lemma 1, unit costs: 2*alpha >= n-floor(|E_retained|/7).
    # Thus any alpha <= t-1 witness must retain at least this many triples.
    lb = (7*(n-2*(t-1))+2)//3
    card = CardEnc.atleast(lits=list(range(1,q+1)), bound=lb,
                           top_id=q, encoding=EncType.totalizer)
    seen, hist = set(), Counter()
    print("HOST", m, "n", n, "orbits", q, "3/5-cycles", dict(sorted(cycles.items())),
          "distinct cycle clauses", len(clauses), "min retained orbits", lb,
          flush=True)

    def with_orbit(adj, h):
        B = adj.copy()
        for u,v in orbits[h-1]:
            B[u] |= 1 << v
            B[v] |= 1 << u
        return B

    with Minisat22(bootstrap_with=sorted(clauses)+card.clauses) as sat:
        sat.set_phases(list(range(1,q+1)))
        while monotonic()-start < seconds:
            if not sat.solve():
                print("UNSAT", m, "alpha lower bound", t, "models by exact alpha",
                      dict(sorted(hist.items())), "distinct IS cuts", len(seen),
                      "seconds", round(monotonic()-start,2), flush=True)
                return
            on = {v for v in sat.get_model() if 1 <= v <= q}
            A = [0]*n
            for h in on:
                A = with_orbit(A,h)
            S = maximum_independent(A)
            k = S.bit_count()
            hist[k] += 1
            if k < t:
                kept = sorted(e for h in on for e in orbits[h-1])
                g = odd_girth(n, kept)
                assert g >= 7 and 2*n > 5*k
                # Independently certify the upper bound on alpha by vertex SAT.
                at = CardEnc.atleast(lits=list(range(1,n+1)), bound=k+1,
                                     top_id=n, encoding=EncType.totalizer)
                with Minisat22(bootstrap_with=at.clauses+
                               [[-u-1,-v-1] for u,v in kept]) as check:
                    assert not check.solve()
                print("HIT", m, "odd girth", g, "alpha", k, "independent set",
                      [v for v in range(n) if S>>v & 1], "retained edges", kept,
                      flush=True)
                return

            # Strengthen the cut: add even cycle-forbidden orbits temporarily
            # while some t-set stays independent. Only actual t-set cuts enter SAT.
            missing = list(set(range(1,q+1))-on)
            rng.shuffle(missing)
            def hits(h, S):
                return any((S>>u & 1) and (S>>v & 1) for u,v in orbits[h-1])
            missing.sort(key=lambda h: hits(h,S))
            for h in missing:
                B = with_orbit(A,h)
                if not hits(h,S):
                    A = B
                else:
                    U = maximum_independent(B,t)
                    if U is not None:
                        A, S = B, U
            while S.bit_count() > t:
                S &= S-1
            cut = [h for h in range(1,q+1) if hits(h,S)]
            assert on.isdisjoint(cut) and tuple(sorted(cut)) not in seen
            for p in sorted(perms):
                C = tuple(sorted(p[h] for h in cut))
                if C not in seen:
                    seen.add(C)
                    sat.add_clause(list(C))
        print("PARTIAL", m, "models by exact alpha", dict(sorted(hist.items())),
              "distinct IS cuts", len(seen), flush=True)

run(6, 45)
run(9, 235)
```
