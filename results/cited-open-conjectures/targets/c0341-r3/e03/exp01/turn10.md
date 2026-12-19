```python
from itertools import combinations, permutations, product
from collections import Counter
from time import monotonic
from pysat.formula import IDPool
from pysat.solvers import Minisat22

# Saturation lemma: an absent terminal pair can be joined by a private
# 2-path if it already has a 2-walk, and by a 3-path otherwise. Neither
# insertion creates an odd cycle shorter than 7. Saturate all terminal
# pairs, even nonplanarly, but use ONLY the planar collar/core edges to
# block colorings. This makes the odd-girth encoding much smaller.
start=monotonic()
deadline=start+274
def edge(a,b): return min(a,b),max(a,b)
def act(m,s,r):
    return sum(1<<((s*i+r)%7) for i in range(7) if m>>i&1)
def anchored(law):
    for r in range(7):
        a=tuple(sorted(act(m,1,r) for m in law))
        if a==tuple(sorted(act(m,-1,6) for m in a)): return a
    raise AssertionError
A,B=map(anchored,[(5,41,42,82,84),(9,37,42,82,84)])
P=[sum(1<<j for j in c) for c in combinations(range(5),2)]

def run(H,c,law,seconds):
    h=max(max(e) for e in H)+1; n=7+h; m=len(c); S=sorted(set(c))
    H=set(H); fixed=[sum(1<<j for j,v in enumerate(law) if v>>i&1) for i in range(7)]
    autos=[p for p in permutations(range(h)) if {edge(p[a],p[b]) for a,b in H}==H]
    # The chosen boundary law is invariant under reflection in the anchor edge.
    qs=set()
    for j in range(m):
        q=c[j:]+c[:j]
        qs.add(min(tuple(p[u] for u in w) for p in autos for w in (q,q[:1]+q[:0:-1])))
    qs=sorted(qs)
    cnf=[]; add=cnf.append; v=IDPool().id
    R={edge(i,(i+1)%7) for i in range(7)}
    core={(7+a,7+b) for a,b in H}; spokes={(i,7+j) for i in range(7) for j in S}
    phys=R|core|spokes
    even={e:v(('even',e)) for e in combinations(range(n),2)}
    unit={e:v(('unit',e)) for e in phys}
    for e,u in unit.items(): add([-u,-even[e]])
    for i,j in combinations(range(7),2):
        d=min(j-i,7-j+i)
        add([even[i,j] if d==2 else -even[i,j]])
        if d==1: add([unit[i,j]])
    for (a,b),u in unit.items():
        for k in range(n):
            if k in (a,b): continue
            e,f=edge(a,k),edge(b,k)
            # No 1+2+2 triangle, and two units force an even pair.
            add([-u,-even[e],-even[f]])
            if f in unit: add([-u,-unit[f],even[e]])
            if e in unit: add([-u,-unit[e],even[f]])

    def step(i,t): return v(('step',i,t))
    for i,t in product(range(7),range(1,m+1)):
        if i==6: add([step(i,t)])
        if i: add([-step(i-1,t),step(i,t)])
        if t>1: add([-step(i,t),step(i,t-1)])
    avail={}
    for i,t in product(range(7),range(m+1)):
        y=avail[i,t]=v(('corner',i,t))
        cond=([step(i,t)] if t else [])+([-step(i-1,t+1)] if i and t<m else [])
        for x in cond: add([-y,x])
        add([y]+[-x for x in cond])
    present={e:v(('spoke',e)) for e in spokes}
    for e,p in present.items(): add([-unit[e],p])
    for q in qs:
        tag=v(('anchor',q))
        for i,j in product(range(7),S):
            p=present[i,7+j]
            ys=[avail[i,t] for t in range(m+1) if q[t%m]==j]
            add([-tag,-p]+ys)
            for y in ys: add([-tag,-y,p])

    # In a saturated physical edge the failure literal for two Petersen
    # colors with 0,1,2 common elements is respectively even, unit, odd.
    fail={}
    for e in core|spokes:
        for j,x in enumerate((even[e],unit[e],-even[e])):
            if e in core or j==1:
                fail[e,j]=x
            else:
                z=fail[e,j]=v(('failure',e,j))
                p=present[e]
                add([-z,x]); add([-z,p]); add([z,-p,-x])

    factors=[]
    for j in range(h):
        T={}
        for a in range(10):
            z=T[a,]=v(('badspokes',j,a))
            add([-z]+[fail[(i,7+j),(fixed[i]&P[a]).bit_count()]
                      for i in range(7) if j in S])
        factors.append(((j,),T))
    for j,k in H:
        factors.append(((j,k),{(a,b):fail[(7+j,7+k),(P[a]&P[b]).bit_count()]
                               for a,b in product(range(10),repeat=2)}))
    while any(vs for vs,_ in factors):
        active=set().union(*(set(vs) for vs,_ in factors))
        def scope(u): return set().union(*(set(vs) for vs,_ in factors if u in vs))
        u=min(active,key=lambda a:(len(scope(a)),a))
        rest=tuple(sorted(scope(u)-{u})); order=rest+(u,)
        group=[(tuple(order.index(j) for j in vs),T) for vs,T in factors if u in vs]
        factors=[(vs,T) for vs,T in factors if u not in vs]
        T={}
        for r in product(range(10),repeat=len(rest)):
            z=T[r]=v(('blocked',u,r))
            for a in range(10):
                w=r+(a,)
                add([-z]+[tab[tuple(w[i] for i in inds)] for inds,tab in group])
        factors.append((rest,T))
    assert len(factors)==1
    add([factors[0][1][()]])
    counts=Counter()
    with Minisat22(bootstrap_with=cnf) as sat:
        for q in qs:
            end=min(deadline,monotonic()+seconds); ans=None
            while monotonic()<end:
                sat.conf_budget(3000)
                ans=sat.solve_limited(assumptions=[v(('anchor',q))])
                if ans is not None: break
            if ans is True:
                import networkx as nx
                model=set(sat.get_model())
                paths=sorted((a,b,1 if unit[a,b] in model else 2 if even[a,b] in model else 3)
                             for a,b in core|spokes if (a,b) in core or present[a,b] in model)
                g=nx.cycle_graph(7); g.add_nodes_from(range(n))
                for a,b,l in paths:
                    nx.add_path(g,[a]+[(a,b,i) for i in range(1,l)]+[b])
                cover=nx.Graph()
                for a,b in g.edges:
                    for p in (0,1): cover.add_edge((a,p),(b,1-p))
                assert min(nx.shortest_path_length(cover,(a,0),(a,1)) for a in g)==7
                g.add_edges_from([('outer',i) for i in range(7)])
                assert nx.check_planarity(g)[0]
                assert not any(all((not x[a]&x[b] if l==1 else
                                    bool(x[a]&x[b]) if l==2 else x[a]!=x[b])
                                   for a,b,l in paths)
                               for t in product(P,repeat=h) for x in [fixed+list(t)])
                print("Verified blocked integral law ONLY:",law,paths,flush=True)
                counts['blocked']+=1
                break
            counts['all extend' if ans is False else 'unfinished']+=1
    return len(qs),counts

cases=[
    ("5 diamond with leaf",[(0,1),(0,2),(0,4),(2,3),(2,4),(3,4)],(0,1,0,2,3,4),B,25),
    ("5 bowtie",[(0,1),(0,2),(0,3),(0,4),(1,2),(3,4)],(0,1,2,0,3,4),B,25),
    ("6 octahedron",[(a,b) for a,b in combinations(range(6),2)
                     if (a,b) not in [(0,3),(1,4),(2,5)]],(0,1,2),A,12),
    ("6 octahedron",[(a,b) for a,b in combinations(range(6),2)
                     if (a,b) not in [(0,3),(1,4),(2,5)]],(0,1,2),B,12),
    ("6 pentagonal wheel",[(0,1),(1,2),(2,3),(3,4),(0,4)]+[(j,5) for j in range(5)],
     (0,1,2,3,4),A,16),
    ("6 pentagonal wheel",[(0,1),(1,2),(2,3),(3,4),(0,4)]+[(j,5) for j in range(5)],
     (0,1,2,3,4),B,16),
    ("6 hexagonal fan",[(0,1),(1,2),(2,3),(3,4),(4,5),(0,5),(0,2),(0,3),(0,4)],
     (0,1,2,3,4,5),A,12),
    ("6 hexagon with central triangle",[(0,1),(1,2),(2,3),(3,4),(4,5),(0,5),(0,2),(2,4),(0,4)],
     (0,1,2,3,4,5),A,12),
]
for name,H,c,law,limit in cases:
    if monotonic()>=deadline: break
    t=monotonic()
    print(name,"A" if law==A else "B","anchor classes / result:",run(H,c,law,limit),
          "seconds",round(monotonic()-t,2),flush=True)
```
