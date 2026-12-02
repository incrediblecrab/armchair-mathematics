```python
from collections import defaultdict
from itertools import combinations
from pysat.solvers import Solver

# Independent check on the actual expanded cell, including every K3,3 cap.
# Vertex bits 0..4 are outer; bits 5..9 are inner. Edge-mask bits are
# outer i--i+1, inner i--i+2, spoke i, in three consecutive groups of five.
def expanded(F, mask):
    k = len(F)
    adj = [[] for _ in range(10+2*k)]
    external = set(range(10,10+2*k))
    mids = {}
    out = {}
    def edge(u,v):
        adj[u].append(v)
        adj[v].append(u)
    def base_edge(u,v,j):
        if not (mask>>j)&1:
            edge(u,v)
            return u
        m = len(adj)
        adj.extend([] for _ in range(8))
        y = m+1
        mids[j] = m
        edge(u,m)
        edge(m,v)
        edge(m,y)
        L,R = range(m+2,m+5),range(m+5,m+8)
        for a in L:
            for b in R:
                if (a,b) != (L[0],R[0]):
                    edge(a,b)
        edge(L[0],y)
        edge(R[0],y)
        return m
    for i in range(5):
        base_edge(i,(i+1)%5,i)
        base_edge(5+i,5+(i+2)%5,5+i)
        if i not in F:
            base_edge(i,5+i,10+i)
        else:
            t = F.index(i)
            edge(10+t,5+i)
            out[i] = base_edge(i,10+k+t,10+i)
    owned = sorted(set(range(len(adj)))-external)
    assert all(len(adj[v])==3 for v in owned)
    assert all(len(adj[v])==1 for v in external)
    clauses = []
    for v in owned:
        for a,b in combinations(adj[v],2):
            triple = [v+1,a+1,b+1]
            clauses.extend((triple,[-i for i in triple]))
    return adj,owned,mids,out,clauses

def witnesses(G,F,x,z,d,all_originals=False):
    adj,owned,mids,out,clauses = G
    k = len(F)
    nb = (10+d)//2
    pins = []
    for t,i in enumerate(F):
        for v,word in ((10+t,x),(5+i,x>>k),(out[i],z),(10+k+t,z>>k)):
            pins.append([(1 if word>>t & 1 else -1)*(v+1)])
    weights = [[-i for i in sub] for sub in combinations(range(1,11),nb+1)]
    weights += [list(sub) for sub in combinations(range(1,11),11-nb)]
    result = {}
    with Solver(name="g3",bootstrap_with=clauses+pins+weights) as S:
        while S.solve():
            black = {i-1 for i in S.get_model() if i>0}
            assert sum(1 if v in black else -1 for v in owned)==d
            assert all(sum((u in black)==(v in black) for u in adj[v])<=1
                       for v in owned)
            c = sum(1<<i for i in range(10) if i in black)
            mid = sum(1<<j for j,v in mids.items() if v in black)
            result[c] = mid
            if not all_originals:
                break
            S.add_clause([-(i+1) if i in black else i+1 for i in range(10)])
    return result

F = (0,2)
for label,mask in (("outer",31),("inner",31<<5)):
    G = expanded(F,mask)
    print("two spokes",label,"state 3 self-loop: D -> (original bits, black midpoint bits)",
          {d:next(iter(witnesses(G,F,3,3,d).items()),None) for d in (-2,0,2)})

F = (0,1,2)
G = expanded(F,0)
for x,z,d in ((28,49,0),(49,28,0),(28,28,-2),(28,28,2)):
    print("plain arc",x,z,d,"witness",next(iter(witnesses(G,F,x,z,d).items()),None))

# These two decorated arcs suffice for all lengths when combined with the
# two weight-zero plain arcs above. Try to compress the original-spin
# certificates; different masks are still allowed different midpoint colors.
arcs = [(28,28),(28,49)]
covers = {arc:defaultdict(set) for arc in arcs}
for extra in range(1024):
    mask = 31+(extra<<5)
    G = expanded(F,mask)
    for x,z in arcs:
        W = witnesses(G,F,x,z,0,True)
        assert W,(mask,x,z)
        for c in W:
            covers[x,z][c].add(extra)
        if extra in (0,1023):
            c = min(W)
            print("decorated example (mask,x,z,original bits,black midpoint bits)",
                  (mask,x,z,c,W[c]))
for arc,C in covers.items():
    todo = set(range(1024))
    cover = []
    while todo:
        c = min(C,key=lambda c:(-len(todo&C[c]),c))
        assert todo&C[c]
        cover.append((c,len(todo&C[c])))
        todo -= C[c]
    print("decorated arc",arc,"all 1024 supported; greedy original-spin cover",
          "(original bits,number of newly covered masks)",cover)
```
