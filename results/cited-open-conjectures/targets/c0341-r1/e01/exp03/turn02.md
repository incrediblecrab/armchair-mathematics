```python
from fractions import Fraction
from functools import reduce
from itertools import chain
from math import gcd, lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog

# Independently certify the one sample whose optimum exceeded its odd-cycle bound.
E = [(0,1),(1,2),(2,3),(0,3),(0,4),(1,4),(2,4),(3,4),
     (0,5),(1,5),(2,5),(3,5)]
d = (1,1,1,1,2,3,5,3,3,2,3,5)
G = nx.Graph()
paths = []
n = 6
for (u,v),length in zip(E,d):
    path = [u,*range(n,n+length-1),v]
    paths.append(path)
    nx.add_path(G,path)
    n += length-1
assert set(G) == set(range(n))
assert nx.check_planarity(G)[0]

# Upper certificate: turn terminal mask multiplicities into an expanded (16:7)-coloring.
counts = [(4,1),(10,1),(17,1),(21,4),(24,1),(26,1),(34,1),(37,2),(42,4)]
masks = list(chain.from_iterable([m]*c for m,c in counts))
palette = set(range(len(masks)))
col = {v:{i for i,m in enumerate(masks) if m>>v&1} for v in range(6)}
assert len(palette) == 16
for path in paths:
    A,B = col[path[0]],col[path[-1]]
    length = len(path)-1
    target = B
    if length%2:
        target = (A-B) | set(sorted(palette-A-B)[:len(A&B)])
    seq = [A]
    for _ in range(length//2):
        C = seq[-1]
        drop,add = sorted(C-target)[:2],sorted(target-C)[:2]
        C1 = (C-set(drop)) | set(add)
        middle = set(sorted(palette-C-C1)[:7])
        seq.extend([middle,C1])
    assert seq[-1] == target
    if length%2:
        seq.append(B)
    for v,C in zip(path,seq,strict=True):
        if v in col:
            assert col[v] == C
        col[v] = C
assert all(len(col[v]) == 7 for v in G)
assert all(col[u].isdisjoint(col[v]) for u,v in G.edges)

# Lower certificate: find weights on actual vertices, then verify them using
# only integer arithmetic and an independent path-DP calculation of alpha_w.
inds = list(nx.find_cliques(nx.complement(G)))
A = np.zeros((len(inds),n),dtype=int)
for i,I in enumerate(inds):
    A[i,I] = 1
r = linprog(-np.ones(n),A_ub=A,b_ub=np.ones(len(A)),bounds=(0,None),method="highs-ds")
assert r.success
q = [Fraction(float(t)).limit_denominator(100000) for t in r.x]
D = lcm(*(t.denominator for t in q))
w = [int(D*t) for t in q]
g = reduce(gcd,w)
w = [v//g for v in w]
assert min(w)>=0

best = -1
for mask in range(64):
    on = lambda v: (mask>>v)&1
    score = sum(w[v]*on(v) for v in range(6))
    for path in paths:
        if len(path)==2 and on(path[0]) and on(path[-1]):
            break
        a,b = 0,0
        for i,v in enumerate(path[1:-1],1):
            allowed = not ((i==1 and on(path[0])) or (i==len(path)-2 and on(path[-1])))
            a,b = b,max(b,a+w[v]) if allowed else b
        score += b
    else:
        best = max(best,score)
assert best == max(sum(w[v] for v in I) for I in inds)
assert 7*sum(w) == 16*best
print("n",n,"paths",paths)
print("weights",w,"total",sum(w),"alpha_w",best,"exact chi_f",Fraction(sum(w),best))
print("expanded (16:7)-coloring verified; terminal mask multiplicities",counts)
```
