```python
from itertools import combinations, permutations, product, combinations_with_replacement
from collections import Counter
from time import monotonic
from pysat.formula import IDPool
from pysat.solvers import Minisat22

start = monotonic()
deadline = start + 274
def edge(a,b): return min(a,b),max(a,b)
def act(m,s,r):
    return sum(1<<((s*i+r)%7) for i in range(7) if m>>i&1)

P=[sum(1<<i for i in c) for c in combinations(range(5),2)]
laws=[(5,41,42,82,84),(9,37,42,82,84)]
def reaches(a,b,l):
    if l==1: return not (a&b)
    if l==2: return bool(a&b)
    if l==3: return a!=b
    return True

# If a degree-three star is equivalent to its three pairwise path
# constraints, replace it inside a small neighborhood by a triangle
# of private paths of the corresponding summed lengths. Every new walk
# lifts to an old walk of the same length, so odd girth cannot decrease.
# This removes one hub and keeps the original fixed rim coloring.
reducible=set()
for ls in combinations_with_replacement((1,2,3),3):
    for xs in product(P,repeat=3):
        if (all(reaches(xs[i],xs[j],ls[i]+ls[j]) for i,j in combinations(range(3),2))
            and not any(all(reaches(a,b,l) for b,l in zip(xs,ls)) for a in P)):
            break
    else: reducible.add(ls)
print("Exactly reducible length triples:", sorted(reducible),flush=True)

def collars(h,H,c,law):
    m=len(c); raw=set(); S=set(c)
    for cuts in combinations(range(7+m-1),m-1):
        p=(-1,)+cuts+(7+m-1,)
        for r in range(7):
            i=r; mask=0
            for u,a,b in zip(c,p,p[1:]):
                for j in range(b-a): mask |= 1<<(7*u+(i+j)%7)
                i+=b-a-1
            raw.add(mask)
    inv=[set() for _ in range(7*h)]
    maximal=[]
    for mask in sorted(raw,key=lambda t:(-t.bit_count(),t)):
        bits=[i for i in range(7*h) if mask>>i&1]
        if set.intersection(*(inv[i] for i in bits)): continue
        maximal.append(mask)
        for i in bits: inv[i].add(mask)
    syms=[(s,r) for s in (-1,1) for r in range(7)
          if tuple(sorted(act(a,s,r) for a in law))==law]
    autos=[p for p in permutations(range(h)) if {p[i] for i in S}==S and
           {edge(p[a],p[b]) for a,b in H}==H]
    cache={(a,s,r):act(a,s,r) for a in range(128) for s,r in syms}
    def canonical(t):
        return min(sum(cache[(t>>(7*j))&127,s,r]<<(7*p[j]) for j in S)
                   for s,r in syms for p in autos)
    return len(maximal),sorted({canonical(t) for t in maximal})

def solve(H,c,law,limit,small_proved):
    H=set(H); h=1+max(max(e) for e in H); n=7+h
    end=min(deadline,monotonic()+limit)
    mx,ts=collars(h,H,c,law)
    pool=IDPool(); v=pool.id; cnf=[]; add=cnf.append
    R={edge(i,(i+1)%7) for i in range(7)}
    core={(7+a,7+b) for a,b in H}
    E=sorted(core|{(i,7+j) for i in range(7) for j in set(c)})
    def path(e,l): return v(('length',e,l))
    present={}; bad={}
    for e in E:
        a,b,d=[path(e,l) for l in (1,2,3)]
        for x,y in combinations((a,b,d),2): add([-x,-y])
        p=present[e]=v(('present',e))
        for x in (a,b,d): add([-x,p])
        add([-p,a,b,d])
        f=v(('equality-fails',e)); add([-f,a,d]); add([-a,f]); add([-d,f])
        bad[e,0]=b; bad[e,1]=a; bad[e,2]=f
        # An absent physical core edge can be added without making a
        # short odd cycle: use length 2 if there is already a 2-walk
        # between its ends, and length 3 otherwise. This only strengthens
        # the coloring constraints. All core edges are drawable together.
        if e in core: add([p])

    if small_proved:
        for j in range(7,n):
            inc=[e for e in E if j in e]
            if len(inc)<3: add([])
            for ex in combinations(inc,2):
                add([present[e] for e in inc if e not in ex])
            for tri in combinations(inc,3):
                other=[present[e] for e in inc if e not in tri]
                for ls in product((1,2,3),repeat=3):
                    if tuple(sorted(ls)) in reducible:
                        add(other+[-path(e,l) for e,l in zip(tri,ls)])

    adj=[set() for _ in range(n)]
    for a,b in R|set(E): adj[a].add(b); adj[b].add(a)
    pats={t:[ls for ls in product((1,2,3),repeat=t) if sum(ls) in (3,5)]
          for t in (3,4,5)}
    def visit(w):
        t=len(w); a=w[-1]
        if t>=3 and w[0] in adj[a] and w[1]<a:
            es=[edge(w[i-1],w[i]) for i in range(t)]
            for ls in pats[t]:
                if all(e not in R or l==1 for e,l in zip(es,ls)):
                    add([-path(e,l) for e,l in zip(es,ls) if e not in R])
        if t<5:
            for b in adj[a]:
                if b>w[0] and b not in w: visit(w+(b,))
    for a in range(n): visit((a,))

    fixed=[sum(1<<j for j,m in enumerate(law) if m>>i&1) for i in range(7)]
    factors=[]
    for j in range(h):
        T={}
        for a in range(10):
            z=T[a,]=v(('badspokes',j,a))
            add([-z]+[bad[(i,7+j),(fixed[i]&P[a]).bit_count()]
                      for i in range(7) if (i,7+j) in present])
        factors.append(((j,),T))
    for j,k in H:
        factors.append(((j,k),{(a,b):bad[(7+j,7+k),(P[a]&P[b]).bit_count()]
                               for a,b in product(range(10),repeat=2)}))
    while any(vs for vs,_ in factors):
        active=set().union(*(set(vs) for vs,_ in factors))
        def scope(u): return set().union(*(set(vs) for vs,_ in factors if u in vs))
        u=min(active,key=lambda j:(len(scope(j)),j))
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
    spoke={7*j+i:present[i,7+j] for j in set(c) for i in range(7)}
    done=0; unknown=[]
    with Minisat22(bootstrap_with=cnf) as sat:
        for budget in (1200,6000,30000):
            todo=ts if budget==1200 else unknown
            unknown=[]
            for t in todo:
                if monotonic()>=end:
                    return mx,len(ts),done,"unfinished"
                sat.conf_budget(budget)
                ans=sat.solve_limited(assumptions=[-p for i,p in spoke.items() if not t>>i&1])
                if ans is None:
                    unknown.append(t); continue
                if ans:
                    model=set(sat.get_model())
                    paths=[(a,b,l) for a,b in E for l in (1,2,3) if path((a,b),l) in model]
                    assert not any(all(reaches(x[a],x[b],l) for a,b,l in paths)
                                   for ass in product(P,repeat=h) for x in [fixed+list(ass)])
                    import networkx as nx
                    g=nx.cycle_graph(7)
                    for a,b,l in paths:
                        nx.add_path(g,[a]+[(a,b,i) for i in range(1,l)]+[b])
                    cover=nx.Graph()
                    for a,b in g.edges:
                        for p in (0,1): cover.add_edge((a,p),(b,1-p))
                    assert min(nx.shortest_path_length(cover,(i,0),(i,1)) for i in range(7))==7
                    g.add_edges_from([('exterior',i) for i in range(7)])
                    assert nx.check_planarity(g)[0]
                    return mx,len(ts),done,("blocked integral law ONLY",paths)
                done+=1
            if not unknown: break
    return mx,len(ts),done,"all extend" if done==len(ts) else "unfinished"

cases=[
    ("5 diamond with leaf",[(0,1),(0,2),(0,4),(2,3),(2,4),(3,4)],(0,1,0,2,3,4),1,78),
    ("5 bowtie",[(0,1),(0,2),(0,3),(0,4),(1,2),(3,4)],(0,1,2,0,3,4),1,60),
    ("6 octahedron",[e for e in combinations(range(6),2) if e not in [(0,3),(1,4),(2,5)]],
     (0,1,2),0,44),
    ("6 octahedron",[e for e in combinations(range(6),2) if e not in [(0,3),(1,4),(2,5)]],
     (0,1,2),1,44),
    ("6 pentagonal wheel",[(0,1),(1,2),(2,3),(3,4),(0,4)]+[(i,5) for i in range(5)],
     (0,1,2,3,4),0,40),
    ("6 pentagonal wheel",[(0,1),(1,2),(2,3),(3,4),(0,4)]+[(i,5) for i in range(5)],
     (0,1,2,3,4),1,40)]
finished5B=True
for name,H,c,j,budget in cases:
    if monotonic()>=deadline: break
    t=monotonic()
    res=solve(H,c,laws[j],budget,name[0]=="5" or j==0 or finished5B)
    if name[0]=="5": finished5B &= res[-1]=="all extend"
    print(name,"AB"[j],"maximal collars / symmetry classes / UNSAT / outcome:",
          res,"seconds",round(monotonic()-t,2),flush=True)
```
