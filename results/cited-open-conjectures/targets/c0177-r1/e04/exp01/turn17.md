```python
import itertools as it, time
from collections import Counter
import networkx as nx
from pysat.card import CardEnc, EncType
from pysat.solvers import Minisat22, Glucose3

start=time.monotonic()
S=(1,1,2,3)
P=[p for p in it.product(*(range(s+1) for s in S)) if p.count(0)==1]
def bits(x):
    while x:
        b=x&-x; yield b.bit_length()-1; x^=b
def accept(m):
    return sum(1<<j for j,q in enumerate(P)
               if any(all(a+1+b>s for a,b,s in zip(P[i],q,S)) for i in bits(m)))
def dom(m,f):
    return all(any(all(x>=y for x,y in zip(P[i],P[j])) for i in bits(m)) for j in f)
fronts=((2,8),(4,10),(3,9,14))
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
autos=list(nx.algorithms.isomorphism.GraphMatcher(F,F).isomorphisms_iter())
assert all(a[r]==r for a in autos)
flag={(u,v):min((a[u],a[v]) for a in autos) for x,y in edges(F) for u,v in ((x,y),(y,x))}
def can(e,f):
    a,b=flag[e],flag[f]; c,d=flag[e[::-1]],flag[f[::-1]]
    return min((a,b),(b,a),(c,d),(d,c))
jobs=Counter(can(e,t) for e in edges(F) for f in edges(F) for t in (f,f[::-1]))
assert len(jobs)==244 and sum(jobs.values())==3200

def sewn(e,f):
    # Preserve edge multiplicities until the simplicity test. If both cuts
    # touch their roots, one matching duplicates the retained root-to-root edge.
    M=nx.disjoint_union(nx.MultiGraph(F),nx.MultiGraph(F))
    M.add_edge(r,n+r)
    u,v=e;x,y=f
    M.remove_edge(u,v);M.remove_edge(n+x,n+y)
    M.add_edges_from(((u,n+x),(v,n+y)))
    assert M.number_of_edges()==81 and all(d==3 for _,d in M.degree())
    dup=[(a,b) for a,b in set(edges(M)) if M.number_of_edges(a,b)>1]
    if dup:
        assert dup==[(r,n+r)] and M.number_of_edges(r,n+r)==2
        return "nonsimple",None
    g=nx.Graph(M)
    return ("connected" if nx.is_connected(g) else "disconnected"),g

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

def all_masks(g):
    N=len(g);es=edges(g);m=len(es)
    ix={(u,v):i for i,(u,v) in enumerate(es)}
    ix.update({(v,u):i for (u,v),i in list(ix.items())})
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
                relax=[sel[i] for i in bits(val)] if d==s else []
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

freq=Counter();examples={};census=Counter();oc=Counter();on_join=Counter();near={}
pool={direct(g,z):(g,z) for g,z in (lc,leaf('ENqg',(0,3)),(F,r))}
complete=True
for j,((e,f),wt) in enumerate(sorted(jobs.items()),1):
    status,g=sewn(e,f);oc[status]+=1;census[status]+=wt
    if status!="connected":continue
    if not nx.has_bridges(g):census['bridgeless']+=wt
    for t,m in all_masks(g):
        freq[m]+=wt
        if t==(r,n+r):on_join[m]+=wt
        if m not in examples:
            examples[m]=(e,f,t)
            h=sub(g,[t]);assert direct(h,54)==m
            pool[m]=(h,54)
            if not any(dom(m,b) for b in fronts):
                near[m]=(e,f,t)
                print("Verified outside invariant",m,[P[i] for i in bits(m)],near[m],flush=True)
    if j%60==0:print("Completed orbits",j,"elapsed",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>252:
        complete=False;break
print("Complete:",complete,"orbit counts",dict(oc),"labelled counts",dict(census),flush=True)
if complete:assert census['nonsimple']==4 and sum(oc.values())==244
assert sum(freq.values())==81*census['connected'] and sum(on_join.values())==census['connected']
print("Labelled single-root placements",sum(freq.values()),"distinct exact masks",len(freq),
      "acceptance frequencies",{a:sum(k for m,k in freq.items() if accept(m)==a) for a in set(map(accept,freq))},flush=True)
print("On the retained edge before subdivision:",dict(sorted(on_join.items())),flush=True)
print("Outside invariant",near,"unordered mask pairs including self",len(pool)*(len(pool)+1)//2,flush=True)
for a,b in it.combinations_with_replacement(pool,2):
    if accept(a)&b:continue
    h,z=pool[a];k,t=pool[b];J=nx.disjoint_union(h,k);J.add_edge(z,len(h)+t)
    assert nx.is_connected(J) and all(d==3 for _,d in J.degree())
    cs,_=raw(J)
    with Glucose3(bootstrap_with=cs,with_proof=True) as q:
        assert not q.solve()
        proof=q.get_proof()
    print("INCOMPATIBLE",a,b,"graph6",nx.to_graph6_bytes(J,header=False).strip().decode(),
          "order",len(J),"clauses",len(cs),"proof lines",len(proof),"last",proof[-1],flush=True)
    break
else:print("No incompatible pair; elapsed",round(time.monotonic()-start,1),flush=True)
```
