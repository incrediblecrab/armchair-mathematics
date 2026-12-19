```python
import numpy as np
import networkx as nx
from pysat.card import ITotalizer
from pysat.solvers import Solver

def seed(n):
    G = nx.cycle_graph(5)
    for v in (0, 2, 6, 9, 12, 15)[:(n-5)//3]:
        x, y = sorted(G[v])
        z = len(G)
        G.add_edges_from([(x,z),(y,z),(v,z+1),(z+1,z+2),(z+2,z)])
    return G

def close_up(a, n):
    for i in range(n):
        h = 1 << i
        b = a.reshape(-1, 2*h)
        np.maximum(b[:,h:], b[:,:h], out=b[:,h:])

def weight_tables(G):
    n = len(G)
    pop = np.zeros(1 << n, dtype=np.uint8)
    for i in range(n):
        h = 1 << i
        pop[h:2*h] = 1 + pop[:h]
    A = np.zeros_like(pop)
    for I in nx.find_cliques(nx.complement(G)):
        A[sum(1 << v for v in I)] = len(I)
    for i in range(n):
        h = 1 << i
        b = A.reshape(-1, 2*h)
        np.maximum(b[:,:h], b[:,h:], out=b[:,:h])
    # At independent S, A[S] is the largest size of an independent extension.
    np.add(A, pop, out=A, where=(A != 0))
    close_up(A, n)
    return pop, A

def cycles(G, E):
    idx = {e:i for i,e in enumerate(E)}
    out = []
    def visit(path):
        u = path[-1]
        for v in G[u]:
            if v == path[0] and len(path) in (5,7) and path[1] < u:
                es = tuple(idx[tuple(sorted(e))] for e in zip(path,path[1:]+[v]))
                out.append((sum(1 << x for x in path), es))
            elif len(path) < 7 and v > path[0] and v not in path:
                visit(path + [v])
    for u in G:
        visit([u])
    return out

def heavy_packing(n, C):
    pent = [(vs,sum(1 << e for e in es)) for vs,es in C if len(es)==5]
    arr = np.zeros(1 << n, dtype=np.uint8)
    def visit(i, V, E, count):
        arr[V] = max(int(arr[V]), count)
        for j in range(i,len(pent)):
            vs,es = pent[j]
            if not (es & E):
                visit(j+1, V|vs, E|es, count+1)
    visit(0,0,0,0)
    close_up(arr,n)
    return arr

def search(G,E,C,pop,A,pack,k):
    n,m = len(G),len(E)
    r = (n+1)//3
    d0 = (k-1)*(r-1)  # certified unit optimum from turn 1
    ub = 2*d0          # twice the cost of the same unit-optimal repair
    score = k*(n+pop.astype(np.int16)) - (2*k+1)*A.astype(np.int16)
    lower = d0 + (k-1)*pack
    # lower is valid: the cost is the unit cost plus stretches on heavy-heavy
    # edges, and each edge-disjoint all-heavy pentagon needs k-1 stretches.
    height = k-1
    last = n
    def var():
        nonlocal last
        last += 1
        return last
    p = list(range(1,n+1))
    s = [[var() for _ in range(height)] for _ in E]
    cnf, price = [], []
    for (u,v),row in zip(E,s):
        cnf.extend([[-row[i],row[i-1]] for i in range(1,height)])
        for t in row:
            q = var()
            cnf.append([-p[u],-p[v],-t,q])
            price.extend([t,q])
    for _,es in C:
        need = (2*k+3-len(es))//2
        L = [t for e in es for t in s[e]]
        if need == 1:
            cnf.append(L)
        elif need == 2:
            cnf.extend(L[:i]+L[i+1:] for i in range(len(L)))
    margin = -1
    while True:
        target = margin+1
        budget = score-target
        possible = budget >= lower
        count = int(possible.sum())
        print("n,k,target, masks surviving packing bound:",n,k,target,count,flush=True)
        if not count:
            break
        with ITotalizer(lits=price,ubound=ub,top_id=last) as tot:
            with Solver(name='g4', bootstrap_with=cnf+tot.cnf.clauses) as sol:
                top = tot.top_id+1
                false = top
                sol.add_clause([-false])
                # A decision diagram maps the double-weight mask to its
                # allowable price. A directed implication suffices at each node.
                table = np.array([-x for x in tot.rhs[:ub+1]],dtype=np.int32)
                nodes = np.where(possible,table[np.clip(budget,0,ub)],false).astype(np.int32)
                offset = 1 << 29
                for i in range(n):
                    lo,hi = nodes[::2],nodes[1::2]
                    code = ((lo.astype(np.int64)+offset) << 30) + (hi.astype(np.int64)+offset)
                    keys,inv = np.unique(code,return_inverse=True)
                    out = []
                    for key in keys.tolist():
                        a,b = (key>>30)-offset,(key% (1<<30))-offset
                        if a == b:
                            out.append(a)
                        else:
                            top += 1
                            sol.add_clause([-top,p[i],a])
                            sol.add_clause([-top,-p[i],b])
                            out.append(top)
                    nodes = np.array(out,dtype=np.int32)[inv]
                root = int(nodes[0])
                if not sol.solve(assumptions=[root]):
                    print("UNSAT at target",target,"best margin",margin,flush=True)
                    break
                M = set(sol.get_model())
                heavy = [v for v in G if p[v] in M]
                mask = sum(1 << v for v in heavy)
                fix = [x if x in M else -x for x in p]
                cost = lambda vec: sum(t*(1+int(u in heavy and v in heavy))
                                        for (u,v),t in zip(E,vec))
                vec = [sum(t in M for t in row) for row in s]
                lo,hi = d0,cost(vec)
                while lo < hi:
                    mid = (lo+hi)//2
                    if sol.solve(assumptions=fix+[-tot.rhs[mid]]):
                        M = set(sol.get_model())
                        vec = [sum(t in M for t in row) for row in s]
                        hi = cost(vec)
                    else:
                        lo = mid+1
                assert hi==cost(vec) and all(len(es)+2*sum(vec[e] for e in es)>=2*k+3 for _,es in C)
                margin = int(score[mask])-hi
                assert margin >= target
                print("witness n,k,heavy,A,D,margin,nonzero_s:",n,k,heavy,int(A[mask]),hi,
                      margin,[(*e,t) for e,t in zip(E,vec) if t],flush=True)

for n in (17,20,23):
    G = seed(n)
    E = sorted(tuple(sorted(e)) for e in G.edges)
    C = cycles(G,E)
    pop,A = weight_tables(G)
    pack = heavy_packing(n,C)
    print("seed",n,"cycle counts",[sum(len(es)==j for _,es in C) for j in (5,7)],
          "unit alpha",int(A[0]),flush=True)
    for k in (2,3):
        search(G,E,C,pop,A,pack,k)
```
