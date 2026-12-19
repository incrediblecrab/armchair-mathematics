```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

# The prompt gives no port diagram. Use square truncations of C_n x P_5,
# including a square at each boundary vertex. Enumerate rather than guess
# the pairing: match the four rows of octagonal faces by adjacent dominoes.
p, f = 3, 4
cells = {(x,y) for x in range(p) for y in range(f)}

def tilings(left):
    if not left:
        yield ()
        return
    x,y = u = min(left)
    for v in {((x+1)%p,y), ((x-1)%p,y), (x,y+1), (x,y-1)} & left:
        for rest in tilings(left-{u,v}):
            yield ((u,v),) + rest

def canonical(t):
    keys = []
    for s in (-1,1):
        for d in range(p):
            for flip in (False,True):
                def image(u):
                    x,y = u
                    return ((s*x+d)%p, f-1-y if flip else y)
                keys.append(tuple(sorted(tuple(sorted((image(u),image(v)))) for u,v in t)))
    return min(keys)

def graph(t,r):
    n = p*r
    rep = {}
    def join(u,v):
        assert u not in rep and v not in rep
        rep[u] = rep[v] = min(u,v)
    for j in range(r):
        for (x,y),(z,b) in t:
            if x == z:
                a = x+p*j
                join((a,max(y,b),0),((a+1)%n,max(y,b),2))
            else:
                a = (x+1)%p if (x+1)%p==z else (z+1)%p
                a += p*j
                join((a,y,1),(a,y+1,3))
    def q(x,y,k):
        u=(x%n,y,k)
        return rep.get(u,u)
    G=nx.Graph()
    for x in range(n):
        for y in range(f+1):
            for k in range(4):
                G.add_edge(q(x,y,k),q(x,y,(k+1)%4))
            for u,v in [(q(x,y,0),q(x+1,y,2))]+(
                    [(q(x,y,1),q(x,y+1,3))] if y<f else []):
                if u!=v: G.add_edge(u,v)
    face=[q(0,0,0),q(1,0,2),q(1,0,1),q(1,1,3),
          q(1,1,2),q(0,1,0),q(0,1,3),q(0,0,1)]
    face=list(dict.fromkeys(face))
    assert len(face)==7 and all(G.has_edge(face[i-1],v) for i,v in enumerate(face))
    return G,face

def odd_girth(G):
    ans=float('inf')
    for s in G:
        d=nx.single_source_shortest_path_length(G,s,cutoff=ans//2 if ans!=float('inf') else None)
        ans=min([ans]+[2*d[u]+1 for u,v in G.edges if u in d and d[u]==d.get(v,-1)])
    return ans

def coloring(G,F,a,b,cycle_target=False):
    idx={v:i for i,v in enumerate(G)}
    def lit(v,j): return a*idx[v]+j+1
    with Solver(name='g4') as S:
        for v in G:
            for J in combinations(range(a),a-b+1): S.add_clause([lit(v,j) for j in J])
            for J in combinations(range(a),b+1): S.add_clause([-lit(v,j) for j in J])
        for u,v in G.edges:
            for j in range(a):
                if cycle_target:
                    S.add_clause([-lit(u,j),lit(v,(j+1)%a),lit(v,(j-1)%a)])
                else:
                    S.add_clause([-lit(u,j),-lit(v,j)])
        if a==7:
            for i,v in enumerate(F):
                for h in range(b): S.add_clause([lit(v,(i+2*h)%7)])
        else:
            for h in range(b):
                S.add_clause([lit(F[0],h)])
                S.add_clause([lit(F[1],b+h)])
        S.conf_budget(6000)
        yes=S.solve_limited()
        if yes:
            model=set(S.get_model())
            sets={v:{j for j in range(a) if lit(v,j) in model} for v in G}
            assert all(len(z)==b for z in sets.values())
            assert all((next(iter(sets[u]))-next(iter(sets[v])))%7 in (1,6)
                       if cycle_target else sets[u].isdisjoint(sets[v]) for u,v in G.edges)
        return {True:"yes",False:"no",None:"budget"}[yes]

T=sorted({canonical(t) for t in tilings(cells)})
print("inequivalent complete pairings:",len(T))
for i,t in enumerate(T):
    G,F=graph(t,1)
    c7=coloring(G,F,7,1,True)
    tight="yes via C7" if c7=="yes" else coloring(G,F,7,3)
    target="yes via 7:3" if tight.startswith("yes") else coloring(G,F,5,2)
    print(i,"pairs",''.join(f'{x}{y}{z}{b} ' for (x,y),(z,b) in t),
          "V,E",len(G),G.number_of_edges(),"planar",nx.check_planarity(G)[0],
          "odd girth",odd_girth(G),"C7",c7,"7:3",tight,"5:2",target,flush=True)
```
