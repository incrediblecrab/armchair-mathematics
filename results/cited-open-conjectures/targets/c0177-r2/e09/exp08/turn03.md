```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.card import ITotalizer
from pysat.solvers import Glucose4

R = (1, 1, 2, 3)
pet = nx.petersen_graph()

def lift(P):
    n = len(P[0])
    g = nx.Graph()
    for r in range(2*n):
        g.add_edges_from((5*r+j, 5*r+(j+1)%5) for j in range(5))
    for j,p in enumerate(P):
        g.add_edges_from((5*t+j, 5*(n+u)+3*j%5) for t,u in enumerate(p))
    assert nx.is_connected(g) and all(d == 3 for _,d in g.degree)
    return g

# A cyclic k-sheet presentation, even one not respecting the marked rims,
# requires an automorphism with all cycles of length k and a covering quotient.
def quotients(g,k):
    aut = 0
    free = 0
    quot = []
    for f in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter():
        aut += 1
        orb = {}
        sizes = []
        for v in g:
            if v in orb:
                continue
            j = len(sizes)
            u = v
            size = 0
            while u not in orb:
                orb[u] = j
                u = f[u]
                size += 1
            assert u == v
            sizes.append(size)
        if set(sizes) != {k}:
            continue
        free += 1
        if any(orb[v] in {orb[u] for u in g[v]} or
               len({orb[u] for u in g[v]}) != 3 for v in g):
            continue
        h = nx.Graph((orb[u],orb[v]) for u,v in g.edges)
        if not any(nx.is_isomorphic(h,q) for q in quot):
            quot.append(h)
    return aut, free, quot

def optimize(g):
    N = len(g)
    rims = N//5
    D = dict(nx.all_pairs_shortest_path_length(g))
    def x(v,c):
        return 1+4*v+c
    hit = [4*N+v+1 for v in range(N)]
    B = [x(v,3) for v in range(N)]
    cnf = []
    for v in range(N):
        cnf.append([x(v,c) for c in range(4)])
        cnf.extend([-x(v,c),-x(v,d)] for c,d in combinations(range(4),2))
        cnf.extend([[-x(v,2),hit[v]],[-x(v,3),hit[v]],[-hit[v],x(v,2),x(v,3)]])
    for u,v in combinations(range(N),2):
        cnf.extend([-x(u,c),-x(v,c)] for c,r in enumerate(R) if D[u][v] <= r)
    with ITotalizer(lits=hit,ubound=2*rims,top_id=5*N) as ht:
        with ITotalizer(lits=B,ubound=rims,top_id=ht.top_id) as bt:
            with Glucose4(bootstrap_with=cnf+ht.cnf.clauses+bt.cnf.clauses) as s:
                assert s.solve()  # Independent unrestricted vertex encoding.
                leastB = next(b for b in range(rims+1) if s.solve(assumptions=[-bt.rhs[b]]))
                prev = rims+1
                frontier = []
                for h in range(rims,2*rims+1):
                    for b in range(leastB,prev):
                        if not s.solve(assumptions=[-ht.rhs[h],-bt.rhs[b]]):
                            continue
                        model = {l for l in s.get_model() if l>0}
                        w = [next(c for c in range(4) if x(v,c) in model) for v in range(N)]
                        assert (sum(c>=2 for c in w),w.count(3)) == (h,b)
                        md = tuple(min((D[u][v] for u,v in combinations(range(N),2)
                                        if w[u] == w[v] == c),default=N) for c in range(4))
                        assert all(d>r for d,r in zip(md,R))
                        cert = ' '.join(''.join(map(str,w[j:j+5])) for j in range(0,N,5))
                        frontier.append((h,b,md,cert))
                        prev = b
                        break
                    if prev == leastB:
                        break
                assert frontier and prev == leastB
    return frontier

q4 = [tuple((t+k)%4 for t in range(4)) for k in range(4)]+[(1,0,2,3)]
qt = [tuple((j+1)%5 if t == j else j if t == (j+1)%5 else t
            for t in range(5)) for j in range(5)]
for fam,q,pars in [("F4",q4,("01234","01243","01324")),("T5",qt,("01234","01243"))]:
    for par in pars:
        P = tuple(q[int(k)] for k in par)
        n = len(P[0])
        g = lift(P)
        aut,free,Q = quotients(g,n)
        two_step = None
        if n == 4:
            _,_,halves = quotients(g,2)
            two_step = sum(any(nx.is_isomorphic(pet,p) for p in quotients(h,2)[2])
                           for h in halves)
        print(fam,par,"automorphisms",aut,"free order-n elements",free,
              "cyclic Petersen quotient",any(nx.is_isomorphic(h,pet) for h in Q),
              "distinct double quotients covering Petersen",two_step,flush=True)
        for h,b,md,cert in optimize(g):
            print("  Pareto (total hits,B)",(h,b),"min distances",md,"|",cert,flush=True)
```
