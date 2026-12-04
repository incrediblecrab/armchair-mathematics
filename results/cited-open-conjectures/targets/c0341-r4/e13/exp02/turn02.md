```python
from itertools import combinations
from collections import Counter, deque
import networkx as nx
from pysat.solvers import Solver

# Recover the rotation system of H from the full plane double.
D = nx.Graph()
keep = set(range(4))
longpaths = {}
next_id = 20
def vertex(h,r,j):
    j %= 4
    return (j+h)%4 if r == 0 else 4+8*h+4*(r-1)+j

def chain(a,b,length,retained=None):
    global next_id
    path = [a,*range(next_id,next_id+length-1),b]
    next_id += length-1
    nx.add_path(D,path)
    if retained is not None:
        keep.update(path[1:-1])
        longpaths[retained] = path

for j in range(4):
    D.add_edge(j,(j+1)%4)
for h in range(2):
    keep.update(vertex(h,r,j) for r in (1,2) for j in (1,2,3))
    for r,lens in enumerate(((11,11,3,3),(11,1,11,3)),1):
        for j,L in enumerate(lens):
            key = (h,"R",r,j) if (r,j) in ((1,1),(2,2)) else None
            chain(vertex(h,r,j),vertex(h,r,j+1),L,key)
    for r,(spokes,diags) in enumerate((
        ((3,2,1,5),(9,1,11,7)), ((1,1,11,1),(1,1,1,9)))):
        for j in range(4):
            chain(vertex(h,r,j),vertex(h,r+1,j),spokes[j])
            key = (h,"D",r,j) if (r,j)==(0,3) else None
            chain(vertex(h,r,j+1),vertex(h,r+1,j),diags[j],key)
    D.add_edge(vertex(h,2,1),vertex(h,2,3))

ok,E = nx.check_planarity(D)
assert ok and (len(D),D.number_of_edges()) == (210,244)
H = D.subgraph(keep).copy()
rot = nx.PlanarEmbedding()
rot.set_data({v:[u for u in E.neighbors_cw_order(v) if u in H] for v in H})
rot.check_structure()
seen = set()
faces = []
for a in sorted(H):
    for b in sorted(H[a]):
        if (a,b) not in seen:
            faces.append(rot.traverse_face(a,b,seen))

def parity_distances(G):
    out = []
    for s in G:
        q = deque([(s,0)])
        dist = {(s,0):0}
        while q and (s,1) not in dist:
            v,p = q.popleft()
            for u in G[v]:
                state = (u,1-p)
                if state not in dist:
                    dist[state] = dist[v,p]+1
                    q.append(state)
        out.append(dist.get((s,1)))
    return out

print("H n,m,face lengths, parity distances:",len(H),H.number_of_edges(),
      Counter(map(len,faces)),Counter(parity_distances(H)))
print("simple facial cycles:",sum(len(set(f))==len(f) for f in faces))
print("face pairs by number of shared vertices:",
      sorted(Counter(len(set(f)&set(g)) for f,g in combinations(faces,2)).items()))

# A single C11 homomorphism suffices if its restriction is folded on both
# faces. Verify every edge and every facial restriction on the same witness.
idx = {v:i for i,v in enumerate(sorted(H))}
def lit(v,c):
    return 11*idx[v]+c%11+1

with Solver(name="g3") as sat:
    for v in H:
        xs = [lit(v,c) for c in range(11)]
        sat.add_clause(xs)
        for a,b in combinations(xs,2):
            sat.add_clause([-a,-b])
    for u,v in H.edges:
        for c in range(11):
            sat.add_clause([-lit(u,c),lit(v,c-1),lit(v,c+1)])
    sat.add_clause([lit(0,0)])
    sat.add_clause([lit(1,1)])
    result = sat.solve()
    print("single H -> C11:",result)
    if result:
        pos = set(x for x in sat.get_model() if x>0)
        label = {v:next(c for c in range(11) if lit(v,c) in pos) for v in H}
        assert all((label[u]-label[v])%11 in (1,10) for u,v in H.edges)
        print("seam:",[label[j] for j in range(4)])
        for h in range(2):
            print("copy",h,"ring 1 then 2, columns 1,2,3:",
                  [label[vertex(h,r,j)] for r in (1,2) for j in (1,2,3)])
            for key,path in longpaths.items():
                if key[0]==h:
                    print(key,"including endpoints:",[label[v] for v in path])
        folds = []
        for f in faces:
            steps = [(label[f[(i+1)%len(f)]]-label[v])%11 for i,v in enumerate(f)]
            if len(f)==13:
                assert sorted((steps.count(1),steps.count(10)))==[1,12]
                folds.append(steps.index(1 if steps.count(1)==1 else 10))
        print("verified full folded facial laws on this one H witness:",len(folds),
              "exceptional edge offsets:",folds)
```
