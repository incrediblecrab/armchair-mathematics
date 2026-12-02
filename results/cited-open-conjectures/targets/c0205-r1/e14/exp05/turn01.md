```python
from itertools import combinations
from collections import Counter
from time import monotonic
import networkx as nx
from pysat.solvers import Glucose4

def shapes(m):
    # A = high-indegree heads, B = high-outdegree tails. Isolates are implicit.
    trees = {}
    for size in range(2, 2*m+1):
        for G in nx.nonisomorphic_trees(size):
            if max(dict(G.degree()).values()) > 4:
                continue
            color = nx.bipartite.color(G)
            for side in (0, 1):
                A = sorted(i for i in G if color[i] == side)
                B = sorted(set(G)-set(A))
                if max(len(A), len(B)) > m:
                    continue
                def rooted(i, parent):
                    return '(' + ''.join(sorted(rooted(j, i) for j in G[i] if j != parent)) + ')'
                key = min(rooted(i, -1) for i in A)
                trees[key] = (len(A), len(B), tuple(
                    (b, a) for b in range(len(B)) for a in range(len(A)) if G.has_edge(B[b], A[a])))
    T = [trees[k] for k in sorted(trees)]
    def rec(first, a, b, H):
        # q=h-m+3; q<=2 would let deletion of all q interface tails cut A off from B.
        if len(H) >= m:
            yield tuple(sorted(H))
        for j in range(first, len(T)):
            da, db, E = T[j]
            if a+da <= m and b+db <= m:
                yield from rec(j, a+da, b+db, H+[(m+b+i, a+k) for i,k in E])
    return sorted(rec(0, 0, 0, []), key=lambda h: (len(h),h))

def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

def reach(rows, live, u):
    seen = todo = 1 << u
    while todo:
        b = todo & -todo
        todo ^= b
        add = rows[b.bit_length()-1] & live & ~seen
        todo |= add
        seen |= add
    return seen

def cuts(rows):
    n = len(rows)
    rev = [sum(1 << i for i in range(n) if rows[i] >> j & 1) for j in range(n)]
    for k in range(3):
        for S in combinations(range(n), k):
            live = ((1 << n)-1) ^ sum(1 << i for i in S)
            u = next(vertices(live))
            L = reach(rows, live, u)
            if L != live:
                yield L, live ^ L
            else:
                R = reach(rev, live, u)
                if R != live:
                    yield live ^ R, R

def witnesses(rows, arcs, avoid=()):
    n = len(rows)
    answer = {}
    for u,v in arcs:
        r = rows.copy()
        assert r[u] >> v & 1
        r[u] ^= 1 << v
        for S in combinations(sorted(set(range(n))-{u,v}-set(avoid)), 2):
            live = ((1 << n)-1) ^ sum(1 << i for i in S)
            if not (reach(r, live, u) >> v & 1):
                answer[u,v] = S
                break
    return answer

def splice(rows):
    p = len(rows)-1
    pred = [i for i in range(p) if rows[i] >> p & 1]
    succ = list(vertices(rows[p]))
    assert len(pred) == len(succ) == 3
    r = [(rows[i] & ((1 << p)-1)) << (copy*p) for copy in (0,1) for i in range(p)]
    for copy in (0,1):
        for i,j in zip(pred, succ):
            r[copy*p+i] |= 1 << ((1-copy)*p+j)
    return r

def exact(lits, k):
    if k < 0 or k > len(lits):
        yield []
        return
    for c in combinations(lits, k+1):
        yield [-i for i in c]
    yield from combinations(lits, len(lits)-k+1)

def test(m, heavy, budget):
    n, p = 2*m+1, 2*m
    V = range(n)
    A, B = set(range(m)), set(range(m,2*m))
    H = set(heavy)
    # In a heavy tree with c edges, Lemma 2.1 bounds the total charge
    # (|L|-1)+(|R|-1) by (c+1)(n-5), since each active endpoint has degree 4.
    G = nx.Graph()
    G.add_edges_from(H)
    if any(len(C)-1 > n-5 for C in nx.connected_components(G)):
        return 'charge', None
    def arc(u,v): return 1+u*n+v
    F = []
    for u in B:
        for v in A:
            F.append([arc(u,v) if (u,v) in H else -arc(u,v)])
    for i in V:
        F.extend(exact([arc(i,j) for j in V if j!=i and not(i in B and j in A)],
                       3+(i in B)-sum(u==i for u,v in H)))
        F.extend(exact([arc(j,i) for j in V if j!=i and not(j in B and i in A)],
                       3+(i in A)-sum(v==i for u,v in H)))
    # Necessary connectivity cuts for the two possible placements of the root.
    for S in combinations(V,2):
        for side in (A, B, A|{p}, B|{p}):
            L, R = side-set(S), set(V)-side-set(S)
            F.append([arc(i,j) for i in L for j in R])
    ws = {}
    for z,(u,v) in enumerate(heavy):
        F.append([-arc(u,p), -arc(p,v)])
        def ids(t): return [1+n*n+(3*z+t)*n+i for i in V]
        L,S,R = ids(0),ids(1),ids(2)
        ws[u,v] = L,R
        F.extend(([L[u]],[R[v]],[-S[p]]))
        for i in V:
            F.extend(([L[i],S[i],R[i]],[-L[i],-S[i]],[-L[i],-R[i]],[-S[i],-R[i]]))
        F.extend(exact([S[i] for i in V if i not in (p,u,v)],2))
        for i in V:
            for j in V:
                if i != j and (i,j)!=(u,v):
                    F.append([-L[i],-R[j],-arc(i,j)])
    for (u,v),(x,y) in combinations(heavy,2):
        if u==x or v==y:
            side = int(u==x)  # common tail: disjoint R; common head: disjoint L
            F.extend([ -ws[u,v][side][i], -ws[x,y][side][i]] for i in V)
    with Glucose4(bootstrap_with=F) as solver:
        while True:
            solver.conf_budget(budget)
            ans = solver.solve_limited()
            if ans is not True:
                return ('unsat' if ans is False else 'unfinished'), None
            model = set(solver.get_model())
            rows = [sum(1 << j for j in V if j!=i and arc(i,j) in model) for i in V]
            bad = set(cuts(rows))
            if not bad:
                return 'seed', rows
            for L,R in bad:
                solver.add_clause([arc(i,j) for i in vertices(L) for j in vertices(R)])

start = monotonic()
for m in (4,5):
    cases = shapes(m)
    stats, unfinished = Counter(), []
    print("m",m,"forest orbits by h",sorted(Counter(map(len,cases)).items()),flush=True)
    for idx,H in enumerate(cases):
        if monotonic()-start > 235:
            print("time limit before orbit",idx,"of",len(cases),flush=True)
            break
        status, rows = test(m,H,3000)
        stats[len(H),status] += 1
        if status == 'unfinished':
            unfinished.append(idx)
        if rows is not None:
            p = 2*m
            assert not list(cuts(rows))
            W = witnesses(rows,H,[p])
            assert len(W)==len(H)
            print("SEED",m,idx,rows,"root-avoiding witnesses",W,flush=True)
            r = splice(rows)
            bad = list(cuts(r))
            edges = [(i,j) for i in range(len(r)) for j in vertices(r[i])]
            degrees = [(r[i].bit_count(),sum(y==i for x,y in edges)) for i in range(len(r))]
            w = witnesses(r,edges)
            print("DOUBLED",r,"degrees",degrees,"deletion sets",1+len(r)+len(r)*(len(r)-1)//2,
                  "failed cuts",bad,"critical arcs",len(w),"/",len(edges),
                  "heavy separators",{e:s for e,s in w.items() if degrees[e[0]][0]>3 and degrees[e[1]][1]>3},
                  flush=True)
            assert not bad and len(w)==len(edges) and (3,3) not in degrees
            break
    print("m",m,"results",sorted(stats.items()),"unfinished indices",unfinished,
          "elapsed",round(monotonic()-start,2),flush=True)
```
