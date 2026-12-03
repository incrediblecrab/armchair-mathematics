```python
import itertools as I
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

R=(1,1,2,3)
O=list(I.permutations(range(3)))
h=nx.petersen_graph()
p=tuple(sorted(h[0]))
h.remove_node(0)
seeds=[("V",nx.empty_graph(1),(0,0,0)),("P",h,p)]
for k,g in enumerate(nx.graph_atlas_g()):
    p=tuple(v for v in g if g.degree(v)==2)
    if len(p)==3 and all(d in (2,3) for v,d in g.degree()) and nx.is_connected(g) and g.subgraph(p).number_of_edges():
        seeds.append((str(k),g,p))

def words(g,p):
    d=dict(nx.all_pairs_shortest_path_length(g))
    b=sorted(v for v in g if min(d[x][v] for x in p)<=2)
    f=[]
    for v in g:
        q=[4*v+c+1 for c in range(4)]
        f.append(q)
        f.extend([-x,-y] for x,y in I.combinations(q,2))
        for w in g:
            if w>v:
                f.extend([-q[c],-(4*w+c+1)] for c,r in enumerate(R) if d[v][w]<=r)
    states=set()
    with Solver(name='g4',bootstrap_with=f) as s:
        while s.solve():
            m=set(s.get_model())
            a={v:next(c for c in range(4) if 4*v+c+1 in m) for v in b}
            s.add_clause([-(4*v+c+1) for v,c in a.items()])
            states.add(tuple((a[x],min([2]+[d[x][v] for v in b if a[v]==2]),
                                   min([3]+[d[x][v] for v in b if a[v]==3])) for x in p))
    return states

def down(s):
    return {u for a in s for u in I.product(*(
        [(c,x,y) for x in range(int(c!=2),i+1) for y in range(int(c!=3),j+1)] for c,i,j in a))}
def maxima(s):
    def inc(a,i,k):
        t=a[i]
        return a[:i]+(t[:k]+(t[k]+1,)+t[k+1:],)+a[i+1:]
    return {a for a in s if all(inc(a,i,k) not in s for i in range(3) for k in (1,2))}
def orient(s,o):
    return {tuple(a[i] for i in o) for a in s}
def geom(g,p):
    return tuple(min(4,nx.shortest_path_length(g,p[i],p[j])) for i,j in I.combinations(range(3),2))
def shape(a):
    return ''.join('ABCD'[t[0]] for t in a)

dd={}
exact={}
for name,g,p in seeds:
    exact[name]=words(g,p)
    dd[name]=down(exact[name])
sym={n:set.intersection(*(orient(dd[n],o) for o in O)) for n,g,p in seeds[1:]}
common=set.intersection(*sym.values())
M=maxima(common)
print("common nonbare requirements",len(common),"maximal",len(M),"colour shapes",Counter(''.join(sorted(shape(a))) for a in M))
print("common maximal sorted",sorted(a for a in M if shape(a)==''.join(sorted(shape(a))) and "A" in shape(a)))
for n,g,p in seeds[1:]:
    print(n,"geometry",geom(g,p),"requirements",len(dd[n]),"maximal",len(maxima(dd[n])),
          "symmetric core",len(maxima(sym[n])),"simulates",[m for m,h,q in seeds[1:] if any(
          orient(dd[n],o)>=dd[m] and all(x>=y for x,y in zip(geom(g,tuple(p[i] for i in o)),geom(h,q))) for o in O)])

def compatible(a,b):
    if any(t[0]==u[0] or t[1]+u[1]<2 or t[2]+u[2]<3 for t,u in zip(a,b)): return False
    return sum(u[0]==3 for u in b)<=1  # nonbare geometry relaxed to all pair distances >=1; cap ports are distance 3
hits=[(a,b) for a in M for b in exact["P"] if compatible(a,b)]
print("common maximal cap hits",len({a for a,b in hits}),"witness pairs",len(hits),min(hits,default=None))
```
