```python
from itertools import combinations, product
from collections import Counter
import networkx as nx
from pysat.solvers import Glucose4

def edge(u, v):
    return (u, v) if u < v else (v, u)

def edges(seq):
    return sorted({edge(u, v) for u, v in seq})

def cycle(o, n):
    return [(o+i, o+(i+1)%n) for i in range(n)]

def var(i, c, k):
    return 1 + k*i + c

def instance(E, k=6, ordinary=2):
    # d=1 iff intersecting; for disjoint edges d=2 iff an edge joins their endpoints.
    S = set(E)
    cnf = []
    for i in range(len(E)):
        row = [var(i,c,k) for c in range(k)]
        cnf.append(row)
        cnf.extend([-a,-b] for a,b in combinations(row,2))
    for (i,e),(j,f) in combinations(enumerate(E),2):
        hit = not set(e).isdisjoint(f)
        if hit or any(edge(a,b) in S for a in e for b in f):
            cnf.extend([-var(i,c,k),-var(j,c,k)] for c in range(0 if hit else ordinary,k))
    return cnf

def line_pairs(E):
    G = nx.Graph()
    G.add_edges_from(E)
    L = nx.line_graph(G)
    ix = {e:i for i,e in enumerate(E)}
    pairs = []
    for a in L:
        i = ix[edge(*a)]
        for b,d in nx.single_source_shortest_path_length(L,a,cutoff=2).items():
            j = ix[edge(*b)]
            if i < j:
                pairs.append((i,j,d))
    return pairs

def solve_checked(s, assumptions, n, pairs):
    if not s.solve(assumptions=assumptions):
        return None
    pos = {p for p in s.get_model() if p>0}
    assert all((abs(p) in pos) == (p>0) for p in assumptions)
    rows = [[c for c in range(6) if var(i,c,6) in pos] for i in range(n)]
    assert all(len(r)==1 for r in rows)
    w = [r[0] for r in rows]
    assert all(w[i]!=w[j] or (d==2 and w[i]<2) for i,j,d in pairs)
    return w

B = cycle(0,15) + [(0,3),(5,8),(10,13),(4,9),(14,25),(36,47)]
for h in range(3):
    o = 15+11*h
    B += cycle(o,11) + [(1+5*h,o+2),(2+5*h,o+7),(o+1,o+8)]
    B += [(o+a,o+b) for a,b in [(0,5),(3,9),(4,6)]]
B = edges(B)
assert len(B)==72 and Counter(a for e in B for a in e)=={v:3 for v in range(48)}
bp = line_pairs(B)
bc = instance(B)
with Glucose4(bootstrap_with=bc) as s:
    w = solve_checked(s,[],len(B),bp)
print("base",len(bc),"clauses; pair counts",dict(Counter(d for i,j,d in bp)),
      "word",None if w is None else ''.join(map(str,w)),flush=True)

def split_K5(code):
    halves = {}
    for i,z in enumerate(code):
        ns = [j for j in range(5) if i!=j]
        halves[i] = {ns[0],ns[1+z]}
    E = [(2*i,2*i+1) for i in range(5)]
    for i,j in combinations(range(5),2):
        E.append((2*i+int(j not in halves[i]),2*j+int(i not in halves[j])))
    return edges(E)

def boundary(E, cut):
    x,y = cut
    u = max(max(e) for e in E)+1
    v = u+1
    ex,ey = edge(x,u),edge(y,v)
    F = edges([e for e in E if e!=cut]+[ex,ey])
    ix = {e:i for i,e in enumerate(F)}
    pairs = line_pairs(F)
    def task(s,c,X,Y):
        A = [var(ix[ex],c,6),var(ix[ey],c,6)]
        for e in F:
            if e not in (ex,ey):
                for root,banned in ((x,X),(y,Y)):
                    if root in e:
                        A.extend(-var(ix[e],b,6) for b in banned)
        return solve_checked(s,A,len(F),pairs)
    with Glucose4(bootstrap_with=instance(F)) as s:
        ordinary = task(s,0,(2,3),(4,5))
        strong = task(s,2,(2,3,4,5),(2,3,4,5))
        induced = (strong is not None, strong is not None)
        if strong is None:
            induced = (task(s,2,(3,4),(5,)) is not None,
                       task(s,2,(3,),(4,5)) is not None)
    return F,ordinary,strong,induced

K4 = list(combinations(range(4),2))
F,a,b,ok = boundary(K4,(0,1))
print("diamond edge order",F,"ordinary",a,"induced",b,flush=True)

counts = Counter()
graphs = Counter()
examples = {}
for code in product(range(3),repeat=5):
    E = split_K5(code)
    with Glucose4(bootstrap_with=instance(E,3,3)) as s:
        classI = s.solve()
    graphs[classI] += 1
    for cut in E:
        F,a,b,(p,q) = boundary(E,cut)
        key = (classI,a is not None,b is not None,p,q)
        counts[key] += 1
        examples.setdefault(key,(code,cut))
print("split graph counts by class I",dict(graphs))
print("(classI,ordinary,strong-induced,induced-2:1,induced-1:2): count, example")
for k,n in sorted(counts.items()):
    print(k,n,examples[k])
```
