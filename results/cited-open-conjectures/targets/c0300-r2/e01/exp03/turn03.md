```python
from itertools import product
import networkx as nx
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

# Compress the worst-case certificate into orbits of one dodecahedral patch.
G = nx.Graph()
for i in range(10):
    G.add_edges_from([(i,(i+1)%10), (i,10+i), (10+i,10+(i+2)%10)])
V = [1,9,18,12,2,3,4,5,6,7,8,11,13,14,15,16,17,19]
idx = {v:i for i,v in enumerate(V)}
H = G.subgraph(V)
autos = [p for p in nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter()
         if {p[0],p[10]} == {0,10}]
assert len(autos) == 4 and {p[V[0]] for p in autos} == set(V[:4])
image = [[1 << idx[p[v]] for v in V] for p in autos]
adj = [sum(1 << idx[u] for u in H[v]) for v in V]
groups = [[] for _ in range(16)]
def enum(rem,s):
    if not rem:
        groups[s&15].append(s)
        return
    b = rem & -rem
    enum(rem^b,s)
    enum((rem^b) & ~adj[b.bit_length()-1], s|b)
enum((1<<18)-1,0)
mx = [max(map(int.bit_count,g),default=-1) for g in groups]
print("Unit-weight maxima in masks 0..15:",mx)

columns = {}
for mask,group in enumerate(groups):
    t = mask.bit_count()
    if t == 3:
        continue
    size = 6 if t == 0 else 8 if t == 4 else 7
    for s in group:
        if s.bit_count() != size:
            continue
        orb = [sum(p[j] for j in range(18) if s>>j&1) for p in image]
        if s != min(orb):
            continue
        col = (t,tuple(sum(u>>j&1 for u in orb) for j in range(18)))
        columns.setdefault(col,s)
cols = list(columns)
N = len(cols)
print("distinct orbit columns:",N)
# Choose 18 local tickets with repetition, then independently apply a uniform
# edge-stabilizing automorphism. Prefer a short table with no two-port masks.
A = np.array([[1]*N, [int(t==0)-int(t==4) for t,_ in cols]] +
             [[counts[j] for _,counts in cols] for j in range(18)] +
             [[int(t==1)-int(t==2) for t,_ in cols]],dtype=int)
lo = np.array([18,0]+[28]*18+[0])
hi = np.array([18,0]+[28]*18+[np.inf])
for allow_two in [False,True]:
    cap = np.array([18 if t!=2 or allow_two else 0 for t,_ in cols])
    mat = np.vstack([np.hstack([A,np.zeros_like(A)]),
                     np.hstack([np.eye(N),-18*np.eye(N)])])
    res = milp(c=np.r_[[int(t==2) for t,_ in cols],np.full(N,20)],
               integrality=np.ones(2*N),
               bounds=Bounds(np.zeros(2*N),np.r_[cap,np.ones(N)]),
               constraints=LinearConstraint(mat,np.r_[lo,np.full(N,-np.inf)],
                                             np.r_[hi,np.zeros(N)]))
    if not res.success:
        print("no table returned; two-port masks allowed:",allow_two,res.message)
        continue
    k = [int(round(z)) for z in res.x[:N]]
    assert all(0<=a<=b for a,b in zip(k,cap))
    mult = [0]*16
    cover = [0]*18
    table = []
    for copies,col in zip(k,cols):
        if not copies:
            continue
        s = columns[col]
        table.append((copies,[V[i] for i in range(18) if s>>i&1]))
        for p in image:
            q = sum(p[i] for i in range(18) if s>>i&1)
            assert q in groups[q&15]
            mult[q&15] += copies
            for i in range(18):
                cover[i] += copies*(q>>i&1)
    assert sum(mult)==72 and cover==[28]*18
    print("tickets (multiplicity, seed vertices):",table)
    print("mask counts out of 72:",mult,"vertex counts:",cover)
    for shift,sign in product(range(4),[1,-1]):
        match = [(shift+sign*i)%4 for i in range(4)]
        back = [sum((b>>j&1)<<i for i,j in enumerate(match)) for b in range(16)]
        F = nx.DiGraph()
        for a,count in enumerate(mult):
            F.add_edge('s',a,capacity=count)
            F.add_edge(16+a,'t',capacity=count)
        pairs = [(a,b) for a,b in product(range(16),repeat=2)
                 if groups[a] and groups[b] and not (a & back[b])]
        for a,b in pairs:
            F.add_edge(a,16+b,capacity=72)
        assert nx.maximum_flow_value(F,'s','t') == 72
        assert max(mx[a]+mx[b] for a,b in pairs)==14
    print("All 8 couplings have integer flow 72; all 8 independence numbers are 14.")
    break
else:
    raise ArithmeticError("No verified orbit certificate")
```
