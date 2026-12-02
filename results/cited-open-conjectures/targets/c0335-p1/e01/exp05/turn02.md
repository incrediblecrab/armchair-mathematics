```python
from itertools import product
from collections import defaultdict, deque
import networkx as nx

def build(b, h, u, v, packed):
    r = u + v - b
    G = nx.Graph()
    G.add_edge((0, ()), (1, ()))
    cells = defaultdict(list)
    for side in range(2):
        cells[(side, 0, 0)].append((side, ()))
        for d in range(1, h+1):
            for path in product(range(b), repeat=d):
                extended = side == 0 or path[0] < r
                cap = (b if extended else 0) if packed else (u, v)[side]
                if d == h and path[-1] >= cap:
                    continue
                G.add_edge((side, path[:-1]), (side, path))
                group = int(packed and not extended)
                cells[(side, group, d)].append((side, path))
    return G, [cells[key] for key in sorted(cells)]

def breadth_first_complete(n, b):
    G = nx.empty_graph(1)
    queue = deque([0])
    while len(G) < n:
        p = queue.popleft()
        for _ in range(min(b + (p == 0), n-len(G))):
            i = len(G)
            G.add_edge(p, i)
            queue.append(i)
    return G

def direct_quotient(G, cells):
    Q = []
    for A in cells:
        rows = set()
        for a in A:
            ds = nx.single_source_shortest_path_length(G, a)
            rows.add(tuple(sum(ds[t] for t in B) for B in cells))
        assert len(rows) == 1
        Q.append(rows.pop())
    return Q

def short_witness(Q, sep, upper):
    def mv(x):
        return [sum(a*b for a,b in zip(row,x)) for row in Q]
    z = [1]*len(Q)
    for _ in range(15):
        z = mv(z)
    M = max(z)
    for scale in range(1,10000):
        x = [(2*scale*a+M)//(2*M) for a in z]
        if min(x) == 0:
            continue
        margins = [(1 if upper else -1)*(sep*a-b) for a,b in zip(x,mv(x))]
        if min(margins) > 0:
            return x, margins
    raise ArithmeticError("no strict integer witness")

for p,sep in [((4,2,3,2),103), ((5,2,3,3),150), ((4,3,3,2),646)]:
    b,h,u,v = p
    n = 2*sum(b**d for d in range(h))+(u+v)*b**(h-1)
    for packed in (True,False):
        G,cells = build(*p,packed)
        assert nx.is_tree(G) and len(G)==n and max(dict(G.degree()).values())==b+1
        if packed:
            assert nx.is_isomorphic(G,breadth_first_complete(n,b))
        Q = direct_quotient(G,cells)
        x,margins = short_witness(Q,sep,packed)
        print(p, "C" if packed else "T", "n,Delta,separator:", (n,b+1,sep),
              "cell sizes:", list(map(len,cells)), "x:",x,
              "signed residual:",margins)
```
