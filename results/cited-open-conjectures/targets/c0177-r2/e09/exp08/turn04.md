```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.card import ITotalizer
from pysat.solvers import Glucose4

R = (1, 1, 2, 3)
reps = {
    "S2": "0001 0011 0110 0111",
    "S3": "0001 0011 0012 0110 0111 0112 0120 0121 0122",
    "S5": "0001 0011 0012 0013 0014 0110 0111 0112 0113 0114 0120 0121 0122 0123 0124 0131 0132 0133 0134 0140 0141 0142 0143 0144",
    "P5": "00012",
}

def graph(fam, par):
    if fam.startswith("S"):
        m = int(fam[1])
        P = [(m,)+tuple(range(1,m))+(0,)]
        P.extend(tuple((t+int(k))%m for t in range(m))+(m,) for k in par)
    else:
        ops = [tuple(range(5)), (1,2,3,4,0), (1,0,3,4,2)]
        P = [ops[int(k)] for k in par]
    n = len(P[0])
    g = nx.Graph()
    for r in range(2*n):
        nx.add_cycle(g, [5*r+j for j in range(5)])
    for j,p in enumerate(P):
        g.add_edges_from((5*t+j,5*(n+u)+3*j%5) for t,u in enumerate(p))
    assert nx.is_connected(g) and all(k == 3 for _,k in g.degree)
    return g

def front(g):
    N = len(g)
    L = N//5
    D = dict(nx.all_pairs_shortest_path_length(g))
    def x(v,c):
        return 1+4*v+c
    clauses = []
    for v in g:
        clauses.append([x(v,c) for c in range(4)])
        clauses.extend([-x(v,c),-x(v,d)] for c,d in combinations(range(4),2))
    for u,v in combinations(g,2):
        clauses.extend([-x(u,c),-x(v,c)] for c,r in enumerate(R) if D[u][v] <= r)
    E,B = [],[]
    for t in range(L):
        a,b,e = (4*N+3*t+i for i in (1,2,3))
        for c,y in [(2,a),(3,b)]:
            occ = [x(5*t+j,c) for j in range(5)]
            clauses.append([-y]+occ)
            clauses.extend([-l,y] for l in occ)
        # Every odd rim contains at least one hit. Its diameter two allows
        # at most one of each kind, so exactly the mixed rims cost an extra hit.
        clauses.extend([[a,b],[-a,-b,e],[-e,a],[-e,b]])
        E.append(e)
        B.append(b)
    with ITotalizer(lits=E,ubound=L,top_id=4*N+3*L) as et:
        with ITotalizer(lits=B,ubound=L,top_id=et.top_id) as bt:
            with Glucose4(bootstrap_with=clauses+et.cnf.clauses+bt.cnf.clauses) as s:
                assert s.solve()
                def bound(t,k):
                    return [] if k == L else [-t.rhs[k]]
                leastB = next(k for k in range(L+1) if s.solve(assumptions=bound(bt,k)))
                best = L+1
                ans = []
                for extras in range(L+1):
                    for k in range(leastB,best):
                        if not s.solve(assumptions=bound(et,extras)+bound(bt,k)):
                            continue
                        model = set(s.get_model())
                        w = [next(c for c in range(4) if x(v,c) in model) for v in range(N)]
                        assert (sum(c>=2 for c in w)-L,w.count(3)) == (extras,k)
                        md = tuple(min((D[u][v] for u,v in combinations(range(N),2)
                                        if w[u] == w[v] == c),default=float("inf"))
                                   for c in range(4))
                        assert all(d>r for d,r in zip(md,R))
                        cert = ' '.join(''.join(map(str,w[j:j+5])) for j in range(0,N,5))
                        ans.append(((extras,k),cert,md))
                        best = k
                        break
                    if best == leastB:
                        break
                assert best == leastB
    return ans

for fam,pars in reps.items():
    hist = Counter()
    for par in pars.split():
        result = front(graph(fam,par))
        key = tuple(p for p,_,_ in result)
        if not hist[key]:
            for p,w,md in result:
                print("FIRST",fam,par,"(extra hits,B)",p,"min distances",md,"|",w,flush=True)
        hist[key] += 1
        print("ROW",fam,par,key,flush=True)
    print("FRONTIER HISTOGRAM",fam,dict(hist),flush=True)
```
