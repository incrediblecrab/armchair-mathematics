```python
from itertools import product, combinations
from collections import Counter
import networkx as nx

P = set(range(4))

def score(g, c, vertices):
    return sum(max(0, min(3, len(g[v])) - len({c[w] for w in g[v]}))
               for v in vertices)

# Exact sector relation. The path is 0,...,k-1, with poles k and k+1
# on opposite sides. Leave only the two endpoint demands to the core.
relations = {}
for k in (3, 4):
    g = nx.path_graph(k)
    poles = (k, k+1)
    g.add_edges_from(product(poles, range(k)))
    required = list(poles) + list(range(1, k-1))
    for proper in (False, True):
        triples = Counter()
        for c in product(range(4), repeat=k+2):
            x, y, p = c[0], c[k-1], c[k]
            if p in (x,y):  # the two boundary edges of the core are proper
                continue
            if proper and any(c[u] == c[v] for u,v in g.edges):
                continue
            if score(g,c,required) == 0:
                triples[p,x,y] += 1
        print("path vertices, proper, endpoints equal/different -> "
              "(#admissible triples, #passing triples, extension counts):",
              k, proper, [
                  (len(ns),sum(n>0 for n in ns),sorted(set(ns)))
                  for eq in (True,False)
                  for ns in [[triples[p,x,y] for p,x,y in product(range(4),repeat=3)
                              if p not in (x,y) and (x==y)==eq]]])
        relations[k,proper] = {(x,y) for p,x,y in triples if triples[p,x,y]}

def compose(R,S):
    return {(x,z) for x,y in R for w,z in S if y==w}

for proper in (False, True):
    short, ordinary = relations[3,proper], relations[4,proper]
    once = compose(short,ordinary)
    print("proper, diagonal states after short+ordinary, unchanged by "
          "each additional ordinary sector:", proper,
          sorted(x for x,y in once if x==y), compose(once,ordinary)==once)

# Smallest tested two-ring failure of the literal recipe: vertices 0..3
# outer, 4..7 inner, 8 hub. All cell diagonals join outer k to inner k+1.
# Append guards 9..20 in the face order below; 21 is the short-path
# interior, 22 its exterior pole, 23,24 the closing interiors, 25 its pole.
faces = [(4+k,4+(k+1)%4,8) for k in range(4)]
for k in range(4):
    j = (k+1)%4
    faces.extend(((k,j,4+j),(k,4+k,4+j)))
inner_faces = []
for z,(a,b,c) in enumerate(faces,9):
    inner_faces.extend(((a,b,z),(b,c,z),(c,a,z)))
for path,p,t in [((0,21,2),1,22),((2,23,24,0),3,25)]:
    for x,y in zip(path,path[1:]):
        inner_faces.extend(((p,x,y),(t,x,y)))
multiplicity = Counter(tuple(sorted(e)) for f in inner_faces for e in combinations(f,2))
g = nx.Graph(list(multiplicity))
boundary = nx.Graph([e for e,n in multiplicity.items() if n==1])
assert set(multiplicity.values()) == {1,2}
assert nx.is_connected(boundary) and all(d==2 for v,d in boundary.degree())
assert nx.check_planarity(g)[0] and len(g)-g.number_of_edges()+len(inner_faces)==1
print("example: vertices, edges, declared triangular inner faces, boundary vertices:",
      len(g),g.number_of_edges(),len(inner_faces),len(boundary))

for name,base in [("literal",(3,1,0,1,2,3,2,3,0)),
                  ("seam",(3,1,0,1,0,2,3,2,1))]:
    choices = []
    bad = []
    for z,f in enumerate(faces,9):
        used = {base[v] for v in f}
        if len(used)==3:
            choices.append(tuple(P-used))
        else:
            bad.append((z,f,tuple(base[v] for v in f)))
            choices.append(tuple(sorted(P)))  # exhaust every possible attempted repair
    hist = Counter()
    best = None
    for guards in product(*choices):
        c = base + guards + (2,1,0,2,1)
        d = score(g,c,g)
        hist[d] += 1
        if best is None or d < best[0]:
            best = (d,c)
    print(name,"bad guard links:",bad,"total deficit histogram:",sorted(hist.items()))
    if best[0]==0:
        print("vertex-order certificate:",best[1])
```
