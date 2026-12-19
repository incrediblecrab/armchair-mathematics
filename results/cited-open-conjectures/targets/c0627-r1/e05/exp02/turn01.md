```python
from itertools import product
from math import comb, prod
import numpy as np
import networkx as nx

A = np.array([(0,0,0),(0,1,1),(1,0,1),(1,1,0),(1,1,1)])
B = np.array([(0,0,0),(1,0,0),(0,1,0),(0,0,1),(1,4,8)])
core = [(i,j) for i in range(5) for j in range(5) if (i < 3) == (j < 3)]
cross = [(0,3),(1,3),(2,4),(3,0),(4,1)]
weights = ([7]*2 + [11]*4 + [15]*7, [3]*3 + [7]*2)
U = np.array([[(mask >> i) & 1 for i in range(5)] for mask in range(32)])

# low[I,J] is the exact minimum of M(I,J) over all labeled placements.
# In each independently permuted block, put the smallest caps in the rectangle.
low = np.zeros((32,32), dtype=int)
for cells, w in zip((core,cross), weights):
    indicator = np.zeros((5,5), dtype=int)
    for i,j in cells:
        indicator[i,j] = 1
    low += np.cumsum([0]+w)[U @ indicator @ U.T]

def margins(kernel, bounds):
    for scalar in range(16):
        res = [(scalar*x) % 16 for x in kernel]
        for v in product(*(range(a, int(b)+1, 16) for a,b in zip(res,bounds))):
            if sum(v) == 96:
                yield v

single = [1,2,4,8,16]
rows = list(margins((-1,1,1,1,-2), low[single,31]))
cols = list(margins((12,-1,-4,-8,1), low[31,single]))
n = comb(13,2)*comb(11,4)*comb(5,2)
print("placements", n, "common cap-bounded margins", len(rows), len(cols))
scores = []
for r,c in product(rows,cols):
    assert not np.any((r @ A) % 16) and not np.any((c @ B) % 16)
    # Exact transport cuts: R(I)+C(J) <= 96+M(I,J) for every I,J.
    slack = 96 + low - (U @ r)[:,None] - (U @ c)[None,:]
    worst = slack.min(axis=1)
    scores.append((int((slack < 0).sum()), -int(worst[1:31].min()),
                   -int(worst.sum()), r, c, worst.tolist()))
scores.sort()
print("universal margin pairs", sum(v[0] == 0 for v in scores))
for bad,_,_,r,c,worst in scores[:3]:
    print("violable rectangles",bad,"R",r,"C",c,"minimum slack by row mask",worst)

if scores and scores[0][0] == 0:
    _,_,_,r,c,_ = scores[0]
    M = np.zeros((5,5), dtype=int)
    for cells,w in zip((core,cross),weights):
        for (i,j),v in zip(cells,w):
            M[i,j] = v
    G = nx.DiGraph()
    for i in range(5):
        G.add_edge("s",i,capacity=r[i])
        G.add_edge(5+i,"t",capacity=c[i])
    for i,j in core+cross:
        G.add_edge(i,5+j,capacity=int(M[i,j]))
    f,flow = nx.maximum_flow(G,"s","t")
    X = np.array([[flow[i].get(5+j,0) for j in range(5)] for i in range(5)])
    total = np.r_[X.sum(axis=1) @ A, X.sum(axis=0) @ B]
    assert M.sum() == 186 and f == X.sum() == 96 and np.all((0 <= X) & (X <= M))
    assert not np.any(total % 16)
    print("covered",n,"uncovered",0)
    print("example M",M.tolist(),"X",X.tolist(),"ordinary sum",total.tolist())
    print("indexed choices for X",prod(comb(int(m),int(x)) for m,x in zip(M.flat,X.flat)))
```
