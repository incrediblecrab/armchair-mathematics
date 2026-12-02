```python
import itertools as it, math, time
from collections import Counter, defaultdict
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22, Glucose3

# Can the tight 27-vertex fragment be made into an incompatible partner?
# Start with its self-join (exactly one endpoint of the bridge must be C).
# Retain that edge, cut one internal edge in each copy, and reconnect the
# four ends across the copies in either way. Test every edge of every
# connected result as the site of a new output-root subdivision.
start=time.monotonic()
S=(1,1,2,3)
P=[p for p in it.product(*(range(s+1) for s in S)) if p.count(0)==1]
def ids(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x^=b
def accept(m):
    return sum(1<<j for j,q in enumerate(P)
               if any(all(a+b+1>s for a,b,s in zip(P[i],q,S)) for i in ids(m)))
def dom(m,f):
    return all(any(all(x>=y for x,y in zip(P[i],p)) for i in ids(m)) for p in f)
fronts=[[P[i] for i in z] for z in [(2,8),(4,10),(3,9,14)]]
def edges(g):return sorted(tuple(sorted(e)) for e in g.edges())
def sub(g,es):
    h=g.copy()
    for r,(u,v) in enumerate(es,len(g)):
        h.remove_edge(u,v);h.add_edges_from(((u,r),(v,r)))
    return h
def leaf(s,e):
    g=nx.from_graph6_bytes(s.encode());return sub(g,[e]),len(g)
lc=leaf('KJ?kcS?QK@?d',(4,7))
h=sub(nx.from_graph6_bytes(b'KIOgcUC_`_?F'),[(0,9),(1,2)])
F=nx.disjoint_union(h,lc[0]);F.add_edge(13,len(h)+lc[1])
r=12;n=len(F)
assert n==27 and F.degree(r)==2 and len(edges(F))==40
def sewn(e,f):
    G=nx.disjoint_union(F,F);G.add_edge(r,n+r)
    u,v=e;x,y=f
    G.remove_edge(u,v);G.remove_edge(n+x,n+y)
    G.add_edges_from(((u,n+x),(v,n+y)))
    return G
autos=list(nx.algorithms.isomorphism.GraphMatcher(F,F).isomorphisms_iter())
assert all(a[r]==r for a in autos)
flag={(u,v):min((a[u],a[v]) for a in autos) for x,y in edges(F) for u,v in ((x,y),(y,x))}
def can(e,f):
    a,b=flag[e],flag[f]; c,d=flag[e[::-1]],flag[f[::-1]]
    return min((a,b),(b,a),(c,d),(d,c))
jobs=Counter(can(e,t) for e in edges(F) for f in edges(F) for t in (f,f[::-1]))
assert sum(jobs.values())==3200
print("Root-preserving automorphisms",len(autos),"directed edge orbits",len(set(flag.values())),
      "rewiring orbits",len(jobs),flush=True)

def X(v,c):return 4*v+c+1
def vertex_clauses(n):
    rows=[]
    for v in range(n):
        xx=[X(v,c) for c in range(4)]
        rows.append(xx);rows.extend([-a,-b] for a,b in it.combinations(xx,2))
    return rows
def raw(g):
    ds=dict(nx.all_pairs_shortest_path_length(g,cutoff=3));cs=vertex_clauses(len(g))
    for u,row in ds.items():
        for v,d in row.items():
            if v>u:cs.extend([-X(u,c),-X(v,c)] for c,s in enumerate(S) if d<=s)
    return cs,ds
def direct(g,r):
    cs,ds=raw(g);out=0
    for i,p in enumerate(P):
        ext=[]
        for c,(v,s) in enumerate(zip(p,S)):
            ext.extend([-X(w,c)] for w,d in ds[r].items() if d<v)
            if v<s:ext.append([X(w,c) for w,d in ds[r].items() if d==v])
        with Glucose3(bootstrap_with=cs+ext) as q:
            if q.solve():out|=1<<i
    return out

# One SAT instance per core for all output sites. A single-edge subdivision
# increases an old distance by one exactly if EVERY old shortest path uses
# the selected edge. Intersect shortest-path edge sets via the BFS layers.
def all_masks(g):
    N=len(g);es=edges(g);m=len(es)
    ix={(u,v):i for i,(u,v) in enumerate(es)}
    ix.update({(v,u):i for i,(u,v) in enumerate(es)})
    ds=dict(nx.all_pairs_shortest_path_length(g,cutoff=3))
    sel=list(range(4*N+1,4*N+m+1))
    amo=CardEnc.atmost(sel,bound=1,top_id=sel[-1],encoding=EncType.seqcounter)
    cs=vertex_clauses(N)+amo.clauses;top=amo.nv
    for u,row in ds.items():
        common={u:0}
        for v,d in sorted(row.items(),key=lambda z:z[1]):
            if not d:continue
            val=-1
            for w in g[v]:
                if row.get(w)==d-1:val &= common[w]|(1<<ix[w,v])
            common[v]=val
            if u>=v:continue
            for c,s in enumerate(S):
                if d>s:continue
                relax=[sel[i] for i in ids(val)] if d==s else []
                cs.append([-X(u,c),-X(v,c)]+relax)
    tests=[]
    for j,(u,v) in enumerate(es):
        dist=[1+min(ds[u].get(w,4),ds[v].get(w,4)) for w in range(N)]
        thresholds={}
        for c,s in ((2,2),(3,3)):
            for t in range(2,s+1):
                top+=1;xs=[X(w,c) for w,d in enumerate(dist) if d<t]
                cs.extend([-top,-x] for x in xs);cs.append([top]+xs)
                thresholds[c,t]=top
        aa=[]
        for i in (0,1,2,3,4,5,12,13,14,15,16):
            p=P[i];c=p.index(0)
            ass=[sel[j]]+[-X(w,c) for w,d in enumerate(dist) if d<=S[c]]
            for (k,t),z in thresholds.items():
                if k!=c:ass.append(z if p[k]>=t else -z)
            aa.append((i,ass))
        tests.append(aa)
    with Minisat22(bootstrap_with=cs) as q:
        for e,aa in zip(es,tests):
            out=0
            for i,ass in aa:
                if q.solve(assumptions=ass):
                    out|=1<<i
                    if i<6:out|=1<<(i+6)
            yield e,out

freq=Counter();examples={};census=Counter();newfront={};broken=Counter()
pool={m:(g,z) for g,z in (lc,leaf('ENqg',(0,3)),(F,r)) for m in [direct(g,z)]}
for j,((e,f),wt) in enumerate(sorted(jobs.items()),1):
    g=sewn(e,f)
    assert set(dict(g.degree()).values())=={3}
    if not nx.is_connected(g):
        census['disconnected wirings']+=wt;continue
    census['connected wirings']+=wt;census['connected orbits']+=1
    if not nx.has_bridges(g):census['bridgeless wirings']+=wt
    for t,m in all_masks(g):
        freq[m]+=wt
        if t==tuple(sorted((r,n+r))):broken[m]+=wt
        if m not in examples:
            examples[m]=(e,f,t)
            h=sub(g,[t]);assert direct(h,54)==m
            pool[m]=(h,54)
            if not any(dom(m,b) for b in fronts):
                newfront[m]=(e,f,t)
                print("Verified outside invariant",m,"profiles",[P[i] for i in ids(m)],
                      "cut flags",e,f,"output edge",t,flush=True)
    if j%100==0:print("Completed rewiring orbits",j,"elapsed",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>252:break
print("Orbit loop",j,"of",len(jobs),"census",dict(census),"weighted single-root placements",sum(freq.values()),flush=True)
assert sum(freq.values())==81*census['connected wirings']
print("Exact masks with weighted counts",dict(sorted(freq.items())),flush=True)
print("On the original join only:",dict(sorted(broken.items())),flush=True)
print("Outside invariant",newfront,"old-plus-new mask pairs",len(pool)*(len(pool)+1)//2,flush=True)
for a,b in it.combinations_with_replacement(pool,2):
    if accept(a)&b:continue
    h,z=pool[a];k,t=pool[b];J=nx.disjoint_union(h,k);J.add_edge(z,len(h)+t)
    cs,_=raw(J)
    with Glucose3(bootstrap_with=cs,with_proof=True) as q:
        assert not q.solve()
        proof=q.get_proof()
    print("INCOMPATIBLE",a,b,"graph6",nx.to_graph6_bytes(J,header=False).strip().decode(),
          "order",len(J),"clauses",len(cs),"proof lines",len(proof),"last",proof[-1],flush=True)
    break
else:print("No incompatible pair; elapsed",round(time.monotonic()-start,1),flush=True)
```
