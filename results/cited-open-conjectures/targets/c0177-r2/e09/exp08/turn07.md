```python
from itertools import product, combinations
import networkx as nx
import numpy as np

R = np.array([1, 1, 2, 3])
words = [w for w in product(range(4), repeat=5)
         if all(w[i] != w[j] or min(j-i, 5-j+i) > R[w[i]]
                for i,j in combinations(range(5), 2))]
assert len(words) == 80
pairs = np.array([a+b for a,b in product(words, repeat=2)], dtype=np.int8)

def make(m, par):
    n = m+1
    P = [(m,)+tuple(range(1,m))+(0,)]
    P += [tuple((t+int(k))%m for t in range(m))+(m,) for k in par]
    g = nx.Graph()
    for r in range(2*n):
        nx.add_cycle(g, range(5*r,5*r+5))
    for j,p in enumerate(P):
        for t,u in enumerate(p):
            g.add_edge(5*t+j,5*(n+u)+3*j%5)
    assert nx.is_connected(g) and all(d == 3 for _,d in g.degree)
    D = np.array([[d[v] for v in range(10*n)] for _,d in
                  sorted(nx.all_pairs_shortest_path_length(g))], dtype=np.int8)
    blocks = [list(range(5*t,5*t+5))+list(range(5*(n+t),5*(n+t)+5)) for t in range(n)]
    return [[D[np.ix_(u,v)] for v in blocks] for u in blocks]

def exact_mm(a,b):
    if (a.dtype == object or b.dtype == object or
        int(a.max())*int(b.max())*a.shape[1] > (1<<63)-1):
        return a.astype(object) @ b.astype(object)
    return a @ b

def count(m, D, single):
    dom = []
    for t in range(m+1):
        keep = np.ones(len(pairs), dtype=bool)
        for i,j in combinations(range(10),2):
            c = pairs[:,i]
            keep &= (c != pairs[:,j]) | (R[c] < D[t][t][i,j])
        if single:
            keep &= ((pairs >= 2).sum(axis=1) == 2)
        dom.append(pairs[keep])
    if not all(map(len,dom)):
        return 0

    def compatible(t,u):
        a,b = dom[t],dom[u]
        ok = np.ones((len(a),len(b)), dtype=bool)
        for i,j in zip(*np.where(D[t][u] <= 3)):
            c = a[:,i,None]
            ok &= (c != b[None,:,j]) | (R[c] < D[t][u][i,j])
        return ok.astype(np.int64)

    # In these two splice parameters the core blocks form a cycle.
    # The extra block can constrain block 0 and at most one neighbour of 0.
    # Check that fact from intact distances before omitting any factor.
    for t,u in combinations(range(m),2):
        if (u-t)%m not in (1,m-1):
            assert D[t][u].min() > 3
    touch = [t for t in range(1,m) if D[t][m].min() <= 3]
    assert len(touch) <= 1 and all(t in (1,m-1) for t in touch)
    last = touch[0] if touch else m-1
    order = [0]+(list(range(m-1,0,-1)) if last == 1 else list(range(1,m)))
    assert order[-1] == last

    # Entry (i,j) counts extra-block words compatible with both endpoints.
    extra = exact_mm(compatible(0,m), compatible(last,m).T)
    closing = compatible(0,last)
    chain = compatible(order[0],order[1])
    for t,u in zip(order[1:],order[2:]):
        chain = exact_mm(chain,compatible(t,u))
    return sum(int(a)*int(b) for a,b in zip(chain[closing!=0],extra[closing!=0]))

for par in ("0001","0110"):
    for m in (2,3,5):
        D = make(m,par)
        full = count(m,D,False)
        one = count(m,D,True)
        assert full > 0 and 0 <= one <= full and full%2 == one%2 == 0
        assert (one == 0) == (par == "0110" and m in (3,5))
        print("S"+str(m),par,"all labelled colourings",full,
              "exactly one A-or-B per pentagon",one,flush=True)
```
