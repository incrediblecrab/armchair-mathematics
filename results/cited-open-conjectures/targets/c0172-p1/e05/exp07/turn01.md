```python
from itertools import combinations, product
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

C = range(4)
def sides(f):
    return list(zip(f, f[1:] + f[:1]))

# The twelve G14 faces not incident with 3, 5 or 9.
old = [(0,1,2),(0,1,7),(0,6,7),(1,2,8),(2,8,10),(2,10,11),
       (4,11,12),(10,11,12),(6,10,12),(6,10,13),(6,7,13),(8,10,13)]
rims = [(0,2,11,4),(0,4,12,6),(1,7,13,8)]
faces = old + [(h,u,v) for h,r in zip((3,5,9),rims) for u,v in sides(r)]
def V(i,j):
    seams = [{0:"a",1:"b",2:"z2",7:"z1"},
             {0:"b",1:"a",2:"z2",7:"z3"},
             {0:"a",2:"b",1:"z3",3:"z4"}]
    return seams[i].get(j, f"{i+1}:{j}")
def lift(i,f):
    return tuple(V(i,j) for j in f)
B = nx.Graph()
for i in range(3):
    for f in faces:
        B.add_edges_from(sides(lift(i,f)))
ok, em = nx.check_planarity(B)
assert ok and (len(B), B.number_of_edges()) == (36,102)
seen = set()
bf = []
for u in B:
    for v in em[u]:
        if (u,v) not in seen:
            bf.append(tuple(em.traverse_face(u,v,seen)))
assert len(bf) == 68 and all(len(f)==3 for f in bf)
removed = {V(i,h) for i in range(3) for h in (3,5,9)}
optional = [f for f in bf if removed.isdisjoint(f)]
assert len(optional)==32
G = B.copy()
G.remove_nodes_from(removed)
P,Q = [],[]
for i in range(3):
    G.remove_edge(V(i,0),V(i,4))
    t = V(i,14)
    G.add_edges_from([(V(i,0),t),(t,V(i,4))])
    P.extend([lift(i,(0,2,11,4,14)), lift(i,(0,6,12,4,14))])
    Q.append(lift(i,(1,7,13,8)))
assert len(G)==30
allr = P+Q
assert all(G.has_edge(u,v) for r in allr for u,v in sides(r))
assert len(optional)+len(allr)==2-len(G)+G.number_of_edges()

# Count the loss specifically due to the two wheels needing the SAME t.
# Keys separate equal and unequal 0,4. The hexagon word has no prescribed colors.
def wheel(r):
    return len(set(r))==3 and all(u!=v for u,v in sides(r))
tab = Counter()
for a,x,y,b,z,w in product(C,repeat=6):
    L = {t for t in C if wheel((a,x,y,b,t))}
    R = {t for t in C if wheel((a,w,z,b,t))}
    k = ("equal" if a==b else "unequal")
    for label,flag in [('total',True),('left',L),('right',R),
                       ('separate',L and R),('joint',L&R)]:
        tab[k,label] += bool(flag)
    tab[k,'joined_with_t'] += len(L&R)
print("hexagon counts:", sorted(tab.items()))

def centers(skip):
    return [j for j in range(9) if j!=skip]
def uncovered(skip):
    covered = {v for j in centers(skip) for v in allr[j]}
    return set(G)-covered

# Try a single, stronger certificate: no optional guard needed for any star,
# every optional triangle rainbow, works whichever pentagon is left outer.
def search(skips, required):
    s = Solver(name='g3')
    nodes = list(G)+[f"h{j}" for j in required]
    idx = {v:4*k+1 for k,v in enumerate(nodes)}
    def lit(v,c): return idx[v]+c
    def neq(u,v):
        for c in C: s.add_clause([-lit(u,c),-lit(v,c)])
    for v in nodes:
        s.add_clause([lit(v,c) for c in C])
        for a,b in combinations(C,2): s.add_clause([-lit(v,a),-lit(v,b)])
    for f in optional:
        for u,v in sides(f): neq(u,v)
    for j in required:
        r = allr[j]
        for u,v in sides(r): neq(u,v)
        for u in r: neq(f"h{j}",u)
    for v in set().union(*(uncovered(skip) for skip in skips)):
        k = min(G.degree(v),3)
        for A in combinations(C,k-1):
            s.add_clause([lit(u,c) for u in G[v] for c in C if c not in A])
    sat = s.solve()
    if sat:
        model = set(s.get_model())
        ans = {v:next(c for c in C if lit(v,c) in model) for v in nodes}
    else: ans = None
    s.delete()
    return ans

def check(ans,skip,guard_all):
    F = G.copy()
    phi = {v:ans[v] for v in G}
    def guard(f,name):
        cs = {phi[v] for v in f}
        assert len(cs)==3
        phi[name] = next(iter(set(C)-cs))
        F.add_edges_from((name,v) for v in f)
    for j in centers(skip):
        h = f"h{j}"
        phi[h] = ans[h]
        F.add_edges_from((h,v) for v in allr[j])
        for k,(u,v) in enumerate(sides(allr[j])):
            guard((u,v,h),f"g{j}:{k}")
    assert all(len({phi[v] for v in f})==3 for f in optional)
    if guard_all:
        for k,f in enumerate(optional): guard(f,f"o{k}")
    counts = Counter(len({phi[u] for u in F[v]}) for v in F)
    assert all(len({phi[u] for u in F[v]})>=min(3,F.degree(v)) for v in F)
    return (len(F), F.number_of_edges(), sorted(counts.items()))

univ = search(list(range(6)),list(range(9)))
print("single all-outer/all-mask certificate:", univ is not None)
def words(ans):
    return [''.join(str(ans[V(i,k)]) for k in (0,1,2,4,6,7,8,10,11,12,13,14))
            for i in range(3)]
for skip in range(6):
    ans = univ or search([skip],centers(skip))
    print("outer",skip,"uncovered",sorted(uncovered(skip)),"universal-mask witness",bool(ans))
    if ans:
        print("  words, centers:", words(ans),
              ''.join(str(ans.get(f"h{j}",'-')) for j in range(9)))
        print("  direct open-neighborhood counts, masks empty/full:",
              check(ans,skip,False),check(ans,skip,True))
print("Each 2-edge path orientation gives the same four hub triangles on its quadrilateral.")
```
