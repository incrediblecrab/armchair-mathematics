```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from time import monotonic
import networkx as nx

G = nx.from_graph6_bytes(b"KHaKAD@CH_`o")
E = sorted(tuple(sorted(e)) for e in G.edges())
V = tuple(range(18))
p,q = 9,16
C = tuple(i for i in V if i not in (p,q))
def mask(xs): return sum(1<<x for x in xs)
def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t
def adjacent(i,j): return i!=j and not set(E[i]).isdisjoint(E[j])
fixed = [(i,j) for i in C for j in C if adjacent(i,j)]
base = [mask(j for j in C if (i,j) in fixed) for i in V]
sample = [3086,37893,24579,240,41128,98840,66440,196680,197216,133504,6147,21505,19458,49236,15364,8752,168192,66436]
M7 = sorted({tuple(sorted((i,j))) for i in C for j in C if not adjacent(i,j) and sample[i]>>j&1})
assert len(M7)==7 and len(set(sum((list(a) for a in M7),[])))==14

@lru_cache(None)
def extend(rest):
    if not rest: return ()
    i = rest[0]
    best = None
    for j in rest[1:]:
        if adjacent(i,j): continue
        t = extend(tuple(x for x in rest if x not in (i,j)))
        if t is None: continue
        t = ((i,j),)+t
        if best is None or sum(a in M7 for a in t)>sum(a in M7 for a in best):
            best=t
    return best
M8 = extend(C)
print("ports",p,q,"partial matching",M7,"full matching",M8,flush=True)

# All nontrivial three-deletion cuts with no bidirected fixed crossing.
# Requiring a crossing for each is equivalent to strong 4-connectivity
# once every vertex has both semidegrees at least four.
Ugraph = nx.Graph()
Ugraph.add_nodes_from(V)
Ugraph.add_edges_from(fixed)
cuts = []
for S in combinations(V,3):
    parts = [mask(a) for a in nx.connected_components(Ugraph.subgraph(set(V)-set(S)))]
    live = sum(parts)
    a = [0]
    for part in parts: a += [t|part for t in a]
    cuts += [(t,t^live) for t in a if min(t.bit_count(),(t^live).bit_count())>=2]
allcuts = (1<<len(cuts))-1
covers = {(i,j):mask(k for k,(u,w) in enumerate(cuts) if (u>>i)&(w>>j)&1)
          for i in V for j in V if i!=j and (i,j) not in fixed}
@lru_cache(None)
def portcover(port,fromport,neighbors):
    z=0
    for i in bits(neighbors):
        z |= covers[port,i] if fromport else covers[i,port]
    return z

@lru_cache(None)
def choices(i,dout,din):
    term = 1<<i
    return tuple((a*term,b*term,c*term,d*term)
                 for a,b,c,d in product(range(2),repeat=4)
                 if sorted((dout+a+c,din+b+d))==[4,5])

def degree_completions(out,inn):
    groups = [choices(i,out[i],inn[i]) for i in C]
    varying = [g for g in groups if len(g)>1]
    initial = [0]*4
    for g in groups:
        if not g: return
        if len(g)==1:
            for j in range(4): initial[j] |= g[0][j]
    for ops in product(*varying):
        ip,op,iq,oq = initial
        for a,b,c,d in ops: ip|=a; op|=b; iq|=c; oq|=d
        for pq,qp in ((0,0),(1,0),(0,1),(1,1)):
            if (sorted((ip.bit_count()+qp,op.bit_count()+pq))==[4,5] and
                sorted((iq.bit_count()+pq,oq.bit_count()+qp))==[4,5]):
                yield ip,op,iq,oq,pq,qp

def audit(r):
    assert all(r[i]>>i&1==0 for i in V)
    D=nx.DiGraph()
    D.add_nodes_from(V)
    D.add_edges_from((i,j) for i in V for j in bits(r[i]))
    assert all(sorted((D.in_degree(i),D.out_degree(i)))==[4,5] for i in V)
    H=D.subgraph(C)
    missing=set(D.edges())
    checked=0
    for d in range(4):
        for S in combinations(V,d):
            live=set(V)-set(S)
            dag=nx.condensation(H.subgraph(live))
            ix=dict(dag.graph["mapping"])
            for z in (p,q):
                if z in live:
                    ix[z]=18+z
                    dag.add_node(ix[z])
            for i,j in D.edges():
                if i in live and j in live and (i not in C or j not in C):
                    dag.add_edge(ix[i],ix[j])
            assert nx.is_strongly_connected(dag)
            checked+=1
            alive=mask(live)
            for i,j in list(missing):
                if i not in live or j not in live: continue
                seen=f=1<<i
                while f and not (seen>>j & 1):
                    t=0
                    for x in bits(f): t |= r[x] & ~(1<<j) if x==i else r[x]
                    f=t & alive & ~seen
                    seen |= f
                if not (seen>>j&1): missing.remove((i,j))
    print("sample rows",r,"deletion checks",checked,"arcs",D.number_of_edges(),
          "removable fixed / all",len(missing.intersection(fixed)),len(missing),flush=True)
    i,j=min(missing.intersection(fixed))
    D.remove_edge(i,j)
    paths=list(nx.node_disjoint_paths(D,i,j))
    assert len(paths)>=4
    print("removable",i,j,"bypass interiors",[path[1:-1] for path in paths],flush=True)

start=monotonic()
for M in (M7,M8):
    counts=Counter()
    distributions=Counter()
    witness=None
    for flip in range(1<<len(M)):
        A=[(j,i) if flip>>k&1 else (i,j) for k,(i,j) in enumerate(M)]
        H=nx.DiGraph()
        H.add_nodes_from(C)
        H.add_edges_from(fixed+A)
        inn=dict(H.in_degree())
        out=dict(H.out_degree())
        bvals=[]
        for i,j in fixed+A:
            H.remove_edge(i,j)
            b=nx.algorithms.connectivity.local_node_connectivity(H,i,j)
            H.add_edge(i,j)
            bvals.append((i,j,b))
        bmax=max(b for i,j,b in bvals)
        counts["orientations"]+=1
        counts["b0-pass orientations"]+=bmax<4
        deg=bypass=strong=0
        prohib=[(1<<i,1<<j,4-b) for i,j,b in bvals if b>=2]
        cov=0
        for a in A: cov |= covers[a]
        for ip,op,iq,oq,pq,qp in degree_completions(out,inn):
            deg+=1
            if bmax>=4: continue
            if any(int(bool(ip&x and op&y))+int(bool(iq&x and oq&y))>=t
                   for x,y,t in prohib): continue
            bypass+=1
            z=(cov|portcover(p,False,ip)|portcover(p,True,op)|
               portcover(q,False,iq)|portcover(q,True,oq))
            if pq: z |= covers[p,q]
            if qp: z |= covers[q,p]
            if z!=allcuts: continue
            strong+=1
            if witness is None:
                r=base[:]
                for x,y in A: r[x]|=1<<y
                for x in bits(ip): r[x]|=1<<p
                for x in bits(iq): r[x]|=1<<q
                r[p]=op|(pq<<q)
                r[q]=oq|(qp<<p)
                witness=r
        counts["completions"]+=deg
        counts["b+r pass"]+=bypass
        counts["strong and b+r pass"]+=strong
        counts["orientations with b+r pass"]+=bool(bypass)
        counts["orientations with strong and b+r pass"]+=bool(strong)
        distributions[min(4,bmax)]+=1
    print("matching size",len(M),"counts",dict(counts),
          "max core bypasses (4 means >=4)",sorted(distributions.items()),flush=True)
    if witness is not None: audit(witness)
print("elapsed",round(monotonic()-start,1))
```
