```python
from itertools import combinations, product
from collections import Counter, defaultdict
from math import gcd
import networkx as nx

# P = [-k,k]^2 * 2 Delta_2, with independent join grades.
# C12 rotates the square by 90 degrees and the triangle by 120 degrees.
# All simplices are unimodular, so the zero box is the only box.
def experiment(k, mask):
    square = list(product(range(-k, k+1), repeat=2))
    triangle = [(i,j,2-i-j) for i in range(3) for j in range(3-i)]
    pts = square + triangle
    idx = {p:i for i,p in enumerate(pts)}
    perm = [idx[-p[1],p[0]] if len(p)==2 else idx[p[2],p[0],p[1]] for p in pts]
    pp = [tuple(range(len(pts)))]
    for _ in range(12):
        pp.append(tuple(perm[i] for i in pp[-1]))
    assert pp[12] == pp[0] and len(set(pp[:12]))==12
    cells = set(product(range(-k,k), repeat=2))
    A, no = [], 0
    while cells:
        x,y = min(cells)
        diag = (mask >> no) & 1
        for _ in range(4):
            cells.remove((x,y))
            c = [idx[x,y],idx[x+1,y],idx[x+1,y+1],idx[x,y+1]]
            A.extend([tuple(c[i] for i in tri) for tri in
                      (((0,1,2),(0,2,3)) if not diag else ((0,1,3),(1,2,3)))])
            x,y,diag = -y-1,x,1-diag
        no += 1
    B = []
    for tri in combinations(triangle,3):
        (x,y,_),(u,v,_),(z,w,_) = tri
        if abs((u-x)*(w-y)-(z-x)*(v-y)) == 1 and all(
            sum(abs(i-j) for i,j in zip(p,q))==2 for p,q in combinations(tri,2)
        ):
            B.append(tuple(idx[p] for p in tri))
    assert len(B)==4
    facets = {tuple(sorted(a+b)) for a in A for b in B}
    assert len(facets)==32*k*k
    def move(f,e):
        return tuple(sorted(pp[e][v] for v in f))
    assert {move(f,1) for f in facets}==facets
    ridges=Counter(z for f in facets for z in combinations(f,5))
    assert set(ridges.values())=={1,2}
    bd={y for z,c in ridges.items() if c==1 for j in range(6) for y in combinations(z,j)}
    def interior(j):
        return {z for f in facets for z in combinations(f,j)}-bd
    assert not interior(2)
    mins, co = interior(3), interior(4)
    def orbitkey(f):
        return min(move(f,e) for e in range(12))
    mr, cr = {f:orbitkey(f) for f in mins}, {f:orbitkey(f) for f in co}
    graph=nx.MultiGraph()
    graph.add_nodes_from(set(mr.values())|set(cr.values()))
    for y in set(cr.values()):
        stabil=[e for e in range(12) if move(y,e)==y]
        flags={min(move(x,e) for e in stabil) for x in combinations(y,3) if x in mins}
        for x in flags:
            graph.add_edge(mr[x],y)
    def trV(e):
        return 1+(2,0,-2,0)[e%4]+3*(e%3==0)
    cost={}
    for x in set(mr.values()):
        stab=[e for e in range(12) if move(x,e)==x]
        num=sum(trV(e)-sum(pp[e][v]==v for v in x) for e in stab)
        assert num%len(stab)==0
        cost[x]=num//len(stab)
        assert cost[x] <= graph.degree(x)-1
    sig=[]
    for nodes in nx.connected_components(graph):
        l=set(nodes)&cost.keys()
        right=len(nodes)-len(l)
        beta=graph.subgraph(nodes).number_of_edges()-len(nodes)+1
        sig.append((len(l),right,beta,right-sum(cost[x] for x in l)))
    # Independent interior counts: barycentric entries positive, sum 2j.
    def sq(i,e): return (2*k*i-1)**2 if e%4==0 else 1
    def tr(j,e): return (2*j-1)*(2*j-2)//2 if e%3==0 else int(j%3==0)
    def I(n,e): return sum(sq(i,e)*tr(n-i,e) for i in range(1,n))
    h=tuple(I(4,e)-trV(e)*I(3,e) for e in range(12))
    assert h[0]==len(co)-3*len(mins)
    assert sum(h)==12*sum(row[-1] for row in sig)
    byorder=tuple(h[next(e for e in range(12) if 12//gcd(e,12)==o)] for o in (1,2,3,4,6,12))
    return (len(mins),len(co),I(3,0),byorder,sum(h)//12), tuple(sorted(sig))

for k in (1,2,3):
    masks = range(1<<(k*k)) if k<=2 else [0,1,7,31,85,170,255,341,510,511]
    signatures=Counter()
    for mask in masks:
        counts, sig=experiment(k,mask)
        signatures[sig]+=1
    print("k",k,"triangulations",len(masks),"min_faces,cofaces,|I_r|,order_traces,multiplicity",counts)
    print("components (minimum-face orbits, coface orbits, cycle rank, invariant contribution):")
    for sig,n in signatures.items():
        print(n, sig)
```
