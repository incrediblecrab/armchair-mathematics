```python
from collections import Counter
from itertools import combinations
import networkx as nx
from pysat.solvers import Solver

# Bypass the incident-zero budget: give every locally eligible forest a
# joint SAT test using one adjacency matrix, including one gate matching.
def oriented_trees(n):
    for g in nx.nonisomorphic_trees(n):
        col = nx.bipartite.color(g)
        x = tuple(v for v in g if not col[v])
        y = tuple(v for v in g if col[v])
        def encode(x, y):
            return len(x), len(y), [(j,i) for i,u in enumerate(x)
                                    for j,v in enumerate(y) if g.has_edge(u,v)]
        yield encode(x,y)
        if len(x) == len(y):
            f = g.copy()
            nx.set_node_attributes(g,col,"side")
            nx.set_node_attributes(f,{v:1-b for v,b in col.items()},"side")
            if nx.is_isomorphic(g,f,node_match=lambda a,b:a["side"] == b["side"]):
                continue
        yield encode(y,x)

trees = {t:list(oriented_trees(t)) for t in range(2,12)}
def subsets(s):
    for t in range(1,len(s)+1):
        yield from combinations(s,t)

def local_costs(shores, nb, H):
    costs = {e:set() for e in H}
    for side,Q in enumerate(shores):
        for U in subsets(Q):
            t = len(U)
            opp = set().union(*(nb[u] for u in U))
            c = 3-len(opp)
            if not 0 <= c <= 2:
                continue
            outside = len(Q)-t
            if outside < c or (c < outside < 3):
                continue
            need = [max(0,4-len(nb[u])) for u in U]
            if max(need) > t-1+c or sum(need) > 3*t-3+c*min(3,t):
                continue
            for z in opp:
                hit = nb[z].intersection(U)
                if len(hit) == 1:
                    v, = hit
                    e = (z,v) if not side else (v,z)
                    costs[e].add(t-1 if not side else 12-t)
    return costs

Slist = [set(s) for t in range(3) for s in combinations(range(15),t)]
assert len(Slist) == 121

def check_shared(shores,nb,H):
    with Solver(name="g4") as sat:
        top = 0
        def var():
            nonlocal top
            top += 1
            return top
        def bound(ls,lo,hi,guard=()):
            if lo > len(ls) or hi < 0 or lo > hi:
                sat.add_clause(list(guard))
                return
            if lo > 0:
                for s in combinations(ls,len(ls)-lo+1):
                    sat.add_clause([*guard,*s])
            if hi < len(ls):
                for s in combinations(ls,hi+1):
                    sat.add_clause([*guard,*(-x for x in s)])
        def anyof(ls):
            if len(ls) == 1:
                return ls[0]
            v = var()
            sat.add_clause([-v,*ls])
            for a in ls:
                sat.add_clause([-a,v])
            return v

        X,Y = shores
        A = {(i,j):var() for i in range(15) for j in range(15)
             if i != j and not (i in Y and j in X)}
        gate = [var() for _ in range(15)]
        support = {e:[] for e in H}
        for side,Q in enumerate(shores):
            def arc(i,j):
                return A[j,i] if side else A[i,j]
            bound([gate[v] for v in Q],3,3)
            for v in Q:
                gs = [arc(v,w) for w in shores[1-side]]
                bound(gs,0,1)
                sat.add_clause([-gate[v],*gs])
                for a in gs:
                    sat.add_clause([-a,gate[v]])
                bound([gate[v]]+[arc(v,w) for w in Q if w != v],3,3)
                bound([arc(w,v) for w in Q if w != v],
                      max(0,4-len(nb[v])),3+8-len(Q)+1-len(nb[v]))
            for U in subsets(Q):
                outside = sorted(set(Q).difference(U))
                opp = set().union(*(nb[u] for u in U))
                inward = [anyof([arc(i,j) for j in U]) for i in outside]
                outward = [anyof([arc(j,i) for j in U]) for i in outside]
                outward += [gate[j] for j in U]
                bound(outward,3,len(outward))
                c = 3-len(opp)
                bound(inward,max(0,c),len(inward))
                if not 0 <= c <= 2:
                    continue
                single = [(p,next(iter(nb[p].intersection(U)))) for p in opp
                          if len(nb[p].intersection(U)) == 1]
                if single:
                    w = var()
                    bound(inward,0,c,[-w])
                    for p,v in single:
                        support[(v,p) if side else (p,v)].append(w)
        for ls in support.values():
            sat.add_clause(ls)

        tested = 0
        while sat.solve():
            tested += 1
            pos = set(v for v in sat.get_model() if v > 0)
            arcs = sorted(set(H) | {e for e,a in A.items() if a in pos})
            D = nx.DiGraph()
            D.add_nodes_from(range(15))
            D.add_edges_from(arcs)
            assert len(arcs) == 53 and all((D.in_degree(v),D.out_degree(v)) != (3,3) for v in D)
            cuts = set()
            for S in Slist:
                G = D.subgraph(set(D)-S)
                root = min(G)
                L = nx.descendants(G,root) | {root}
                if len(L) == len(G):
                    R = nx.ancestors(G,root) | {root}
                    if len(R) == len(G):
                        continue
                    L = set(G)-R
                cuts.add((frozenset(L),frozenset(set(G)-L)))
            if cuts:
                for L,R in cuts:
                    assert not any(i in L and j in R for i,j in H)
                    sat.add_clause([a for (i,j),a in A.items() if i in L and j in R])
                continue
            blockers = {}
            for e in arcs:
                i,j = e
                D.remove_edge(i,j)
                for S in Slist:
                    if i not in S and j not in S and not nx.has_path(D.subgraph(set(D)-S),i,j):
                        blockers[e] = sorted(S)
                        break
                D.add_edge(i,j)
            assert len(blockers) == 53
            print("CERTIFIED: 121/121 intact; arc-to-blocker mapping:",blockers,flush=True)
            return True,tested
        return False,tested

def run():
    counts = Counter()
    for a in range(2,7):
        for xa,ya,ea in trees[a]:
            for xb,yb,eb in trees[13-a]:
                sx = 2+xa+xb
                if sx not in (7,8):
                    continue
                shores = (tuple(range(sx)),tuple(range(sx,15)))
                H = [(sx+y,2+x) for y,x in ea]+[(sx+ya+y,2+xa+x) for y,x in eb]
                nb = [set() for _ in range(15)]
                for y,x in H:
                    nb[y].add(x)
                    nb[x].add(y)
                counts["forest types"] += 1
                if any(sum(max(0,len(nb[v])-4) for v in Q) > 8-len(Q) for Q in shores):
                    continue
                counts["degree feasible"] += 1
                costs = local_costs(shores,nb,H)
                if not all(costs.values()):
                    continue
                counts["joint instances"] += 1
                forced = [0]*15
                for (y,x),cs in costs.items():
                    forced[y] += min(cs)
                    forced[x] += 11-max(cs)
                excesses = [(v,forced[v],14-max(4,len(nb[v]))) for v in range(15)
                            if forced[v] > 14-max(4,len(nb[v]))]
                found,tested = check_shared(shores,nb,H)
                counts["models checked"] += tested
                print("orders", (a,13-a), "|X|",sx,"H",sorted(H),
                      "overfull lines (vertex,forced,available)",excesses,
                      "shared SAT, ignoring line budgets:", "CERTIFIED" if found else "UNSAT",
                      "intact models tested",tested,flush=True)
                if found:
                    return
    print("exhausted",dict(counts))
run()
```
