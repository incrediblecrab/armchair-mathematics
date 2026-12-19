```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

codes = ["GPq?jG","OqMB?KO?G@?A?B?@?AO?B","OhcGGc@GG?_@?@O?_@K@@",
         "OhcGIC@?GC_@?@?C__K@@","OhdGGC@?G?_@?H?C_GKC@",
         "OlCHGD@?G?_H@@?A`?K?`","Ohc?G?D_o?GPHA??ACGQA"]
pieces = []
for k,code in enumerate(codes):
    g = nx.from_graph6_bytes(code.encode())
    aut = list(nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter())
    for r in sorted(g):
        if g.degree(r)==3 and r==min(f[r] for f in aut):
            h = g.copy()
            h.remove_node(r)
            pieces.append(((k,r),h,tuple(sorted(g[r]))))
q=nx.Graph()
for i in range(7):
    q.add_edges_from([(i,(i+1)%7),(i,7+i),(7+i,7+(i+2)%7)])
q.remove_node(9)
q.remove_edge(0,1)
pieces += [('Q',q,(1,2,11)),
           ('S',nx.Graph([(0,4),(4,1),(0,5),(5,1),(0,2),(2,3),(3,1),(5,6)]),(4,6,6))]
ps=[]
for name,h,ports in pieces:
    S=list(nx.find_cliques(nx.complement(h)))
    V=list(h)
    A=np.array([[int(v in s) for s in S] for v in V])
    lp=linprog(np.ones(len(S)),A_ub=-A,b_ub=-np.ones(len(V)),method="highs-ds")
    assert lp.success
    rat=lambda z: Fraction(float(z)).limit_denominator(10**6)
    x=list(map(rat,lp.x))
    w=list(map(rat,-lp.ineqlin.marginals))
    assert min(x+w)>=0 and sum(x)==sum(w)
    assert all(sum(x[i] for i,s in enumerate(S) if v in s)>=1 for v in V)
    assert all(sum(z for v,z in zip(V,w) if v in s)<=1 for s in S)
    ps.append(1/sum(x))
print("exact local optima:",[(p,[pieces[i][0] for i in range(len(ps)) if ps[i]==p])
                             for p in sorted(set(ps))],flush=True)

K=range(4)
P=list(permutations(range(3)))
neighbors=[tuple(j for j in K if j!=i) for i in K]
tet=list(permutations(K))
def sig(ms,d):
    h=[0]*8
    for c in range(d):
        h[sum(((x>>c)&1)<<i for i,x in enumerate(ms))]+=1
    return tuple(h)
def perm(s,p):
    z=[0]*8
    for a in range(8):
        z[sum(((a>>j)&1)<<i for i,j in enumerate(p))]=s[a]
    return tuple(z)
def reorder(f,p):
    return frozenset(perm(s,p) for s in f)

def setup(g,d,b):
    ids={v:j for j,v in enumerate(g)}
    var=lambda v,c:1+d*ids[v]+c
    clauses=[[var(v,c) for c in t] for t in combinations(range(d),d-b+1) for v in g]
    clauses.extend([-var(u,c),-var(v,c)] for u,v in g.edges for c in range(d))
    return Solver(name='g4',bootstrap_with=clauses),var
def pins(var,vertex,m,d):
    return [var(vertex,c)*(1 if m>>c&1 else -1) for c in range(d)]
def model(g,sl,var,d,b):
    pos={x for x in sl.get_model() if x>0}
    out={v:sum(1<<c for c in [c for c in range(d) if var(v,c) in pos][:b]) for v in g}
    assert all(z.bit_count()==b for z in out.values())
    assert all(not(out[u]&out[v]) for u,v in g.edges)
    return out

def run(d,b):
    cols=[sum(1<<c for c in t) for t in combinations(range(d),b)]
    canonical={}
    for y,z in product(cols,repeat=2):
        t=(cols[0],y,z)
        canonical.setdefault(sig(t,d),t)
    owners={}
    orientations={}
    for k,(name,h,ports) in enumerate(pieces):
        if ps[k]<Fraction(b,d):
            continue
        sl,var=setup(h,d,b)
        good=set()
        with sl:
            for s,t in canonical.items():
                a=[l for v,m in zip(ports,t) for l in pins(var,v,m,d)]
                if sl.solve(assumptions=a):
                    out=model(h,sl,var,d,b)
                    assert tuple(out[v] for v in ports)==t
                    good.add(s)
        if not good:
            print("NO integer local coloring:",name,(d,b),flush=True)
            continue
        for p in P:
            f=reorder(good,p)
            ordered=tuple(ports[j] for j in p)
            # Keep genuinely repeated vertices distinct from equal-color profiles.
            eq=tuple(ordered[i]==ordered[j] for i,j in combinations(range(3),2))
            key=(eq,f)
            orientations[k,p]=key
            if key not in owners or len(h)<len(pieces[owners[key][0]][1]):
                owners[key]=k,ordered
    mins=sorted([k for k in owners if not any(j[0]==k[0] and j[1]<k[1] for j in owners)],
                key=lambda k:(k[0],len(k[1]),sorted(k[1])))
    idof={k:i for i,k in enumerate(mins)}
    def moved(key,p):
        eq,f=key
        pairs=dict(zip(combinations(range(3),2),eq))
        return (tuple(pairs[tuple(sorted((p[i],p[j])))] for i,j in combinations(range(3),2)),
                reorder(f,p))
    trans={(k,p):idof[moved(key,p)] for k,key in enumerate(mins) for p in P}
    moves=[[(u[i],tuple(neighbors[i].index(u.index(j)) for j in neighbors[u[i]])) for i in K] for u in tet]
    def orb(a):
        states=set()
        for mv in moves:
            t=[0]*4
            for i,(j,p) in enumerate(mv):
                t[j]=trans[a[i],p]
            states.add(tuple(t))
        return states
    print("palette",d,b,"oriented families",len(owners),"minimal",
          [(pieces[owners[k][0]][0],owners[k][1],len(k[1])) for k in mins],flush=True)
    repgraphs=[]
    for key in mins:
        i,t=owners[key]
        repgraphs.append((pieces[i][1],t))
    tally=Counter()
    labeled=Counter()
    failures=[]
    first=None
    seen=set()
    for a in product(range(len(mins)),repeat=4):
        if a in seen:
            continue
        orbset=orb(a)
        seen.update(orbset)
        g=nx.Graph()
        for i,k in enumerate(a):
            h,_=repgraphs[k]
            g.add_nodes_from((i,v) for v in h)
            g.add_edges_from(((i,u),(i,v)) for u,v in h.edges)
        for i,j in combinations(K,2):
            g.add_edge((i,repgraphs[a[i]][1][neighbors[i].index(j)]),
                       (j,repgraphs[a[j]][1][neighbors[j].index(i)]))
        assert max(dict(g.degree()).values())<=3
        if any(nx.triangles(g).values()):
            status="triangle"
        else:
            sl,var=setup(g,d,b)
            u,v=next(iter(g.edges))
            fixed=pins(var,u,(1<<b)-1,d)+pins(var,v,((1<<b)-1)<<b,d)
            with sl:
                if sl.solve(assumptions=fixed):
                    out=model(g,sl,var,d,b)
                    ms=[tuple(out[i,v] for v in repgraphs[k][1]) for i,k in enumerate(a)]
                    assert all(sig(t,d) in mins[k][1] for k,t in zip(a,ms))
                    if first is None and len(set(a))>=3:
                        first=(a,ms)
                    status="certified"
                else:
                    status="not integer-colorable"
                    failures.append(a)
        tally[status]+=1
        labeled[status]+=len(orbset)
    print("palette",d,b,"symmetry classes",dict(tally),"labeled",dict(labeled),
          "sample minimal assignment / certified port masks",first,flush=True)
    print("unresolved minimal assignments:",failures[:30],"total",len(failures),flush=True)
run(8,3)
run(5,2)
```
