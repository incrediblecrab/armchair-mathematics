```python
# The graph6 is missing. Test the neighborhood obstruction without guessing
# the seed: UNSAT would imply that *every* possible Table 10 witness fails it.
from itertools import combinations
from multiprocessing import Process
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
import networkx as nx

def test():
    n = 24
    V = range(n)
    pool = IDPool()
    cnf = []
    blue = {(i,j): pool.id(("blue",i,j)) for i,j in combinations(V,2)}
    def e(i,j):
        return blue[tuple(sorted((i,j)))]

    # L(t,i,j): some red alternating path of order t in [i,j]
    # starts at its minimum i. R is the reflected version, starting at j.
    # Only implications from actual paths to flags are needed.
    def L(t,i,j): return pool.id(("L",t,i,j))
    def R(t,i,j): return pool.id(("R",t,i,j))
    for t in range(2,9):
        for i,j in combinations(V,2):
            if j-i+1 < t:
                continue
            if t == 8:
                cnf.extend([[e(i,j), -R(7,i+1,j)], [e(i,j), -L(7,i,j-1)]])
                continue
            if j-i+1 > t:
                cnf.extend([[-L(t,i,j-1), L(t,i,j)], [-R(t,i+1,j), R(t,i,j)]])
            left = [e(i,j), L(t,i,j)]
            right = [e(i,j), R(t,i,j)]
            if t > 2:
                left.append(-R(t-1,i+1,j))
                right.append(-L(t-1,i,j-1))
            cnf.extend([left,right])

    # In a bipartite blue neighborhood each side is a red clique, hence
    # has size <= 7. Flags give an actual bipartition if a model exists.
    for v in V:
        others = [x for x in V if x != v]
        sides = [[pool.id(("side",v,k,x)) for x in others] for k in range(2)]
        a,b = sides
        for h,x in enumerate(others):
            cnf.extend([[-e(v,x),a[h],b[h]], [-a[h],e(v,x)], [-b[h],e(v,x)],
                        [-a[h],-b[h]], [-b[h],*a[:h]]])
        for side in sides:
            for h,k in combinations(range(len(others)),2):
                cnf.append([-side[h],-side[k],-e(others[h],others[k])])
            cnf.extend(CardEnc.atmost(side,7,vpool=pool,
                                      encoding=EncType.seqcounter).clauses)
    for Q in combinations(V,4):
        cnf.append([-e(x,y) for x,y in combinations(Q,2)])

    print("Universal neighborhood obstruction test:", pool.top, "variables,",
          len(cnf), "clauses", flush=True)
    with Solver(name="cadical195", bootstrap_with=cnf) as s:
        if not s.solve():
            print("UNSAT: no Table 10 witness can have all neighborhoods bipartite.",
                  flush=True)
            return
        model = set(s.get_model())
    G = nx.Graph()
    G.add_nodes_from(V)
    G.add_edges_from(xy for xy,val in blue.items() if val in model)
    paths = [(0,7,1,6,2,5,3,4),(7,0,6,1,5,2,4,3)]
    counts = [0,0]
    for Q in combinations(V,8):
        for k,path in enumerate(paths):
            if all(not G.has_edge(Q[x],Q[y]) for x,y in zip(path,path[1:])):
                counts[k] += 1
    bad = [v for v in V if not nx.is_bipartite(G.subgraph(G[v]))]
    assert counts == [0,0] and not bad
    print("SAT: the published avoidance properties do not imply an odd",
          "neighborhood cycle. Compatibility example only, NOT the published seed:",
          nx.to_graph6_bytes(G,header=False).strip(), "red counts", counts,
          "nonbipartite neighborhoods", bad, flush=True)

if __name__ == "__main__":
    p = Process(target=test)
    p.start()
    p.join(265)
    if p.is_alive():
        p.terminate()
        p.join()
        print("Universal test timed out; no inference about the fixed witness.")
```
