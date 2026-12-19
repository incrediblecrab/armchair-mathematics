```python
from itertools import combinations
from collections import Counter
import networkx as nx
from pysat.solvers import Minisat22

C = range(4)
rim = (1,2,5,8,11,14,17,16,13,10,7,4)
slit = (2,4,5,7,8,10,11,13,14,16)
G = nx.Graph((i,j) for i in range(20) for j in range(i+1,min(20,i+4)))
G.remove_edges_from(zip(slit,slit[1:]))
U = sorted(set(G)-set(rim))

def disk_check(g, boundary):
    h = g.copy()
    apex = max(h)+1
    h.add_edges_from((apex,v) for v in boundary)
    assert h.number_of_edges() == 3*len(h)-6
    ok, emb = nx.check_planarity(h)
    assert ok
    order = list(emb.neighbors_cw_order(apex))
    assert all(frozenset((order[i-1],order[i])) in
               {frozenset((boundary[j-1],boundary[j])) for j in range(len(boundary))}
               for i in range(len(order)))

disk_check(G,rim)
assert len(U)==8 and nx.is_connected(G.subgraph(U))

def representatives():
    def extend(w):
        if len(w)==12:
            if w[-1]!=w[0]:
                yield w
            return
        for a in range(min(3,max(w)+1)+1):
            if a!=w[-1]:
                yield from extend(w+(a,))
    yield from extend((0,1))

def lists_witness(w):
    lists = [tuple(x for x in C if x not in
                   (w[2*j],w[2*j+1],w[(2*j+2)%12])) for j in range(6)]
    def walk(p):
        if len(p)==6:
            return p if p[-1]!=p[0] else None
        for x in lists[len(p)]:
            if not p or x!=p[-1]:
                q=walk(p+(x,))
                if q is not None:
                    return q
        return None
    return walk(())

alt=(0,1)*6
bad=(0,1,2)*4
assert lists_witness(bad) is None and lists_witness(alt) is not None
assert len(set(alt[:3]))==2  # a guard in this ear would fail

def var(v,a): return 4*v+a+1
clauses=[]
for v in G:
    clauses.append([var(v,a) for a in C])
    clauses.extend([-var(v,a),-var(v,b)] for a,b in combinations(C,2))
for v in U:
    k=min(3,G.degree(v))
    for forbidden in combinations(C,k-1):
        clauses.append([var(t,a) for t in G[v] for a in C if a not in forbidden])
for i,v in enumerate(rim):
    clauses.extend([-var(v,a),-var(rim[i-1],a)] for a in C)

# The 12 even-shift/reflection identifications of each phase have the
# same answer: they just rotate or reverse the undirected six-list cycle.
def reindex(w,s,d):
    return tuple(w[(s+d*i)%12] for i in range(12))
def bits(w):
    return tuple(lists_witness(w[s:]+w[:s]) is not None for s in (0,1))

hist=Counter()
labeled=Counter()
examples={}
universe=Counter()
with Minisat22(bootstrap_with=clauses) as sat:
    for w in representatives():
        b=bits(w)
        universe[b]+=1
        if not sat.solve(assumptions=[var(v,a) for v,a in zip(rim,w)]):
            continue
        model=None
        hist[b]+=1
        labeled[b]+=12 if max(w)==1 else 24
        for s in range(2):
            if b[s] and s not in examples:
                if model is None:
                    pos=set(sat.get_model())
                    model=[next(a for a in C if var(v,a) in pos) for v in range(20)]
                    assert all(len({model[t] for t in G[v]})>=min(3,G.degree(v)) for v in U)
                examples[s]=(w,model)
assert sum(universe.values())==22144
print("cap n,m,U:",len(G),G.number_of_edges(),U)
print("phase bits (even,odd): all cyclic words / realizable orbits / realizable labeled")
for b in sorted(universe):
    print(b,universe[b],hist[b],labeled[b])
for s in range(2):
    print("phase",s,"surviving orbits/labeled",sum(n for b,n in hist.items() if b[s]),
          sum(n for b,n in labeled.items() if b[s]))

# Construct the actual glued graph, using vertices 20+2j and 21+2j
# successively on the outer face, and check open neighborhoods directly.
def glue(r,w,model):
    F=G.copy()
    col=model.copy()+[0]*24
    q=lists_witness(w)
    assert q is not None
    for j in range(6):
        a,b,c=r[2*j],r[2*j+1],r[(2*j+2)%12]
        u,v,t=20+2*j,21+2*j,20+(2*j+2)%12
        col[u]=q[j]
        for face in ((a,b,u),(b,c,u),(c,u,v),(c,v,t)):
            F.add_edges_from(combinations(face,2))
        for k,face in enumerate(((a,b,u),(b,c,u))):
            g=32+2*j+k
            F.add_edges_from((g,z) for z in face)
            missing=set(C)-{col[z] for z in face}
            assert len(missing)==1
            col[g]=missing.pop()
    disk_check(F,tuple(range(20,32)))
    seen=[len({col[t] for t in F[v]}) for v in range(len(F))]
    assert all(n>=min(F.degree(v),3) for v,n in enumerate(seen))
    return q,''.join(map(str,col)),dict(sorted(Counter(seen).items()))

for s in range(2):
    if s not in examples:
        print("EMPTY phase",s)
        continue
    w,model=examples[s]
    for shift in range(s,12,2):
        for d in (1,-1):
            ww=reindex(w,shift,d)
            q,col,seen=glue(reindex(rim,shift,d),ww,model)
            if shift==s and d==1:
                print("witness phase/rim/lists/full coloring/seen:",s,ww,q,col,seen)
print("controls: periodic 012 rejected; alternating 01 passes annulus, fails guarded ear")
```
