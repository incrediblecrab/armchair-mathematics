```python
from itertools import combinations
from collections import Counter, defaultdict
from threading import Timer
import networkx as nx
from pysat.card import CardEnc, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Solver

G = nx.from_graph6_bytes(b"KHaKAD@CH_`o")
E = sorted(tuple(sorted(e)) for e in G.edges())
V = tuple(range(18))
F = (1 << 18)-1
p,q = 9,16
P = (1<<p)|(1<<q)
C = F^P
def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t
def mask(it): return sum(1<<x for x in it)
def var(i,j): return 1+18*i+j
L = [mask(j for j in V if i!=j and not set(E[i]).isdisjoint(E[j])) for i in V]
B = [L[i]&C if C>>i & 1 else 0 for i in V]
N = [C & ~L[i] & ~(1<<i) for i in V]
fixed = [(i,j) for i in V for j in bits(B[i])]
base = nx.Graph()
base.add_nodes_from(V)
base.add_edges_from(fixed)
pool = IDPool(start_from=325)
s = Solver(name='g4')
def equal(xs,k):
    for cl in CardEnc.equals(lits=xs,bound=k,vpool=pool).clauses: s.add_clause(cl)
def OR(xs):
    a=pool.id()
    s.add_clause([-a]+xs)
    for x in xs: s.add_clause([a,-x])
    return a
inc=[[] for i in V]
for i,j in combinations(V,2):
    if L[i]>>j & 1:
        if B[i]>>j & 1:
            s.add_clause([var(i,j)])
            s.add_clause([var(j,i)])
    else:
        xs=[var(i,j),var(j,i)] if C>>i & C>>j & 1 else [pool.id()]
        inc[i]+=xs
        inc[j]+=xs
for xs in inc: equal(xs,1)
hi=[pool.id() for i in V]
s.add_clause([hi[p]])
equal(hi,9)
for i in V:
    if C>>i & 1:
        out=[OR([var(i,j) for j in bits(N[i])]),var(i,p),var(i,q)]
        inn=[OR([var(j,i) for j in bits(N[i])]),var(p,i),var(q,i)]
    else:
        out=[var(i,j) for j in V if j!=i]
        inn=[var(j,i) for j in V if j!=i]
    equal(out+[-hi[i]],5-B[i].bit_count())
    equal(inn+[hi[i]],5-B[i].bit_count())

# Local feasibility of a sole fixed crossing: each core vertex has
# at most one matching incidence (in or out) and two ports.
def types(i,u,w):
    out_ok = F & ~(1<<i)
    in_ok = out_ok
    if u>>i & 1: out_ok &= ~w
    if w>>i & 1: in_ok &= ~u
    if P>>i & 1:
        return [h for h in (0,1)
                if out_ok.bit_count()>=4+h and in_ok.bit_count()>=5-h]
    baseout = B[i].bit_count()+(out_ok&P).bit_count()
    basein = B[i].bit_count()+(in_ok&P).bit_count()
    return [h for h in (0,1)
            if any(baseout+a>=4+h and basein+b>=5-h
                   for a,b in [(0,0),(int(bool(out_ok&N[i])),0),(0,int(bool(in_ok&N[i])))])]

def unions(parts):
    a=[0]
    for part in parts: a += [x|part for x in a]
    return a
def cross(u,w):
    return [var(i,j) for i in bits(u) for j in bits(w & ~B[i])]
dom=defaultdict(list)
raw=Counter()
filtered=Counter()
for S in combinations(V,3):
    live = F ^ mask(S)
    h = base.subgraph(bits(live))
    parts = [mask(x) for x in nx.connected_components(h)]
    for u in unions(parts)[1:-1]:
        w = live^u
        if min(u.bit_count(),w.bit_count())>=2: s.add_clause(cross(u,w))
    for i,j in nx.bridges(h):
        part = next(t for t in parts if t>>i & 1)
        f=seen=1<<i
        while f:
            t=0
            for x in bits(f): t |= B[x] & ~(1<<j) if x==i else B[x]
            f=t & part & ~seen
            seen |= f
        assert not (seen>>j & 1)
        for ext in unions([t for t in parts if t!=part]):
            a=seen|ext
            b=live^a
            if min(a.bit_count(),b.bit_count())<2: continue
            for x,y,u,w in ((i,j,a,b),(j,i,b,a)):
                raw[x,y]+=1
                ts=[types(k,u,w) for k in V]
                if not all(ts) or 1 not in ts[x] or 0 not in ts[y]: continue
                filtered[x,y]+=1
                z=pool.id()
                dom[x,y].append(z)
                for k,options in enumerate(ts):
                    if len(options)==1:
                        s.add_clause([-z,hi[k] if options[0] else -hi[k]])
                for e in cross(u,w): s.add_clause([-z,-e])
bad=[]
for i,j in fixed:
    z=pool.id()
    bad.append(z)
    s.add_clause([-hi[i],hi[j],z]+dom[i,j])
print("fixed arcs",len(fixed),"raw directed bridge cuts",sum(raw.values()),
      "locally eligible",sum(filtered.values()),"arcs with eligible cuts",len(filtered),flush=True)

def rows():
    m={x for x in s.get_model() if x>0}
    return [mask(j for j in V if j!=i and var(i,j) in m) for i in V]
def score(r):
    D=nx.DiGraph()
    D.add_nodes_from(V)
    D.add_edges_from((i,j) for i in V for j in bits(r[i]))
    assert D.number_of_edges()==81 and all(sorted((D.in_degree(i),D.out_degree(i)))==[4,5] for i in V)
    rem=[]
    for i,j in fixed:
        if D.out_degree(i)==4 or D.in_degree(j)==4: continue
        D.remove_edge(i,j)
        if nx.algorithms.connectivity.local_node_connectivity(D,i,j)>=4: rem.append((i,j))
        D.add_edge(i,j)
    return rem
def solve(assumptions,seconds):
    timer=Timer(seconds,s.interrupt)
    timer.start()
    try: return s.solve_limited(assumptions=assumptions,expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()
assert solve([],15)
rbest=rows()
rem=score(rbest)
upper=len(rem)
lower=1
print("unoptimized upper",upper,flush=True)
with ITotalizer(lits=bad,ubound=upper,top_id=pool.top) as tot:
    for cl in tot.cnf.clauses: s.add_clause(cl)
    while upper>lower:
        t=(upper+lower)//2
        ans=solve([-tot.rhs[t]],32)
        print("at most",t,"removable fixed arcs:",ans,flush=True)
        if ans is None: break
        if ans:
            rbest=rows()
            rem=score(rbest)
            upper=len(rem)
            assert upper<=t
        else: lower=t+1
s.delete()
D=nx.DiGraph()
D.add_nodes_from(V)
D.add_edges_from((i,j) for i in V for j in bits(rbest[i]))
H=D.subgraph(bits(C)).copy()
missing=set(D.edges())
checked=0
for d in range(4):
    for S in combinations(V,d):
        live=F^mask(S)
        dag=nx.condensation(H.subgraph(bits(live)))
        ix=dict(dag.graph["mapping"])
        for z in bits(P&live):
            ix[z]=18+z
            dag.add_node(ix[z])
        for i,j in D.edges():
            if live>>i & live>>j & 1 and (P>>i & 1 or P>>j & 1):
                dag.add_edge(ix[i],ix[j])
        assert nx.is_strongly_connected(dag)
        checked+=1
        for i,j in list(missing):
            if not (live>>i & live>>j & 1): continue
            seen=f=1<<i
            while f and not (seen>>j & 1):
                t=0
                for x in bits(f): t |= rbest[x] & ~(1<<j) if x==i else rbest[x]
                f=t & live & ~seen
                seen |= f
            if not (seen>>j & 1): missing.remove((i,j))
assert set(rem)==missing.intersection(fixed) and checked==988
print("minimum removable fixed arcs bounds",lower,upper,"rows",rbest,
      "deletion checks",checked,"all arcs critical/removable",81-len(missing),len(missing),
      "removable fixed",rem,flush=True)
hist=Counter()
for i,j in list(H.edges()):
    H.remove_edge(i,j)
    b=nx.algorithms.connectivity.local_node_connectivity(H,i,j)
    H.add_edge(i,j)
    r=sum(D.has_edge(i,z) and D.has_edge(z,j) for z in (p,q))
    hist[b,r]+=1
print("winning completion core (b,r) histogram",sorted(hist.items()))
if rem:
    i,j=rem[0]
    D.remove_edge(i,j)
    paths=list(nx.node_disjoint_paths(D,i,j))
    assert len(paths)>=4
    print("fixed arc",i,j,"bypass interiors",[t[1:-1] for t in paths])
```
