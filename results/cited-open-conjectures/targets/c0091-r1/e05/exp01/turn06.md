```python
import itertools as I
from collections import Counter, defaultdict
import networkx as nx
import numpy as np
from pysat.solvers import Solver

def fragments():
    yield 4,[(0,1),(1,2),(2,3),(3,0)]
    layer=[((0,1),)*3,((0,0),(0,1),(1,1))]
    for n in (2,4,6,8):
        new=[]; buckets=defaultdict(list)
        def add(E):
            E=tuple(sorted(tuple(sorted(e)) for e in E)); G=nx.Graph()
            for e,m in Counter(E).items(): G.add_edge(*e,m=str(m))
            k=nx.weisfeiler_lehman_graph_hash(G,edge_attr='m')
            if any(nx.is_isomorphic(G,H,edge_match=lambda a,b:a['m']==b['m']) for H in buckets[k]): return
            new.append(E); buckets[k].append(G)
        for E in layer:
            B=sorted(set(E)); G=nx.Graph()
            for e,m in Counter(E).items(): G.add_edge(*e,m=m)
            perms={tuple(B.index(tuple(sorted((p[a],p[b])))) for a,b in B)
                   for p in nx.algorithms.isomorphism.GraphMatcher(
                       G,G,edge_match=lambda a,b:a['m']==b['m']).isomorphisms_iter()}
            seen=set()
            for sub in I.combinations_with_replacement(range(len(E)),4):
                z=Counter(sub); groups=defaultdict(list)
                for i,e in enumerate(E): groups[e].append(z[i])
                key=tuple(tuple(sorted(groups[e])) for e in B)
                if key in seen or any((a==b and min(L)<2) or L.count(0)>1
                                      for (a,b),L in zip(B,key)): continue
                seen.update(tuple(key[i] for i in p) for p in perms)
                edges=[]; t=n
                for (a,b),L in zip(B,key):
                    for k in L:
                        path=[a,*range(t,t+k),b]
                        edges.extend(zip(path,path[1:])); t+=k
                yield n+4,edges
            if n==8: continue
            for i,(a,b) in enumerate(E):
                R=E[:i]+E[i+1:]
                add(R+((a,n),(n,b),(n,n+1),(n+1,n+1)))
                add(R+((a,n),(n,n+1),(n,n+1),(n+1,b)))
                for j in range(i+1,len(E)):
                    c,d=E[j]
                    add(E[:i]+E[i+1:j]+E[j+1:]+((a,n),(n,b),(c,n+1),(n+1,d),(n,n+1)))
        layer=new

def canon(t):
    d={};return tuple(d.setdefault(x,len(d)) for x in t)
def encode(n,E,q):
    C=[]; g=[[] for _ in range(n+4)]
    X=lambda v,a:1+q*v+a
    for v in range(n+4):
        C.append([X(v,a) for a in range(q)])
        C.extend([-X(v,a),-X(v,b)] for a,b in I.combinations(range(q),2))
    for u,v in I.chain(E,((n-4+j,n+j) for j in range(4))):
        g[u].append(v); g[v].append(u); C.extend([-X(u,a),-X(v,a)] for a in range(q))
    bad=[t for t in I.product(range(q),repeat=3) if len(set(t))!=2]
    for v in range(n):
        assert len(g[v])==3
        C.extend([-X(u,a) for u,a in zip(g[v],t)] for t in bad)
    return C

# Restrict every joining edge to the same fixed colour matching {01,23}.
# A successful join under this restriction is still an exact four-colour certificate.
q=4
raw=[canon(t+tuple(a^1 for a in t)) for t in I.product(range(4),repeat=4)]
P=sorted(set(raw)); ix={p:j for j,p in enumerate(P)}
lookup=np.array([ix[p] for p in raw],np.uint8)
orders=list(I.permutations(range(4)))
perm=np.array([[ix[canon(tuple(p[i] for i in r)+tuple(p[i+4] for i in r))] for p in P] for r in orders])
F=list(fragments()); signatures={}; empty=[]; planted=[]; tab=[]
for i,(n,E) in enumerate(F):
    with Solver(name='g4',bootstrap_with=encode(n,E,4)) as s:
        v=np.array([s.solve(assumptions=[1+4*(n-4+j)+x for j,x in enumerate(p)]) for p in P],np.uint8)
        if not v.any() and s.solve(): empty.append(i)
    with Solver(name='g4',bootstrap_with=encode(n,E,5)) as s:
        planted.append(s.solve(assumptions=[1+5*(n-4+j)+x for j,x in enumerate((0,0,0,0,1,2,3,4))]))
    rr=[]
    for j,b in enumerate(np.packbits(v[perm],axis=1,bitorder='little')):
        k=int.from_bytes(b,'little');signatures.setdefault(k,(i,j));rr.append(k)
    tab.append(rr)
print("matching-pattern universe",len(P),"fragment count",len(F),
      "four-feasible with empty matching projection",len(empty),
      "by order",sorted(Counter(F[i][0] for i in empty).items()),
      "planted among these",sum(planted[i] for i in empty),flush=True)

# Enumerate the ten matching-edge states, normalized by setting colour 0 at vertex 0 on edge 01.
edges=list(I.combinations(range(5),2))
seq=np.arange(4**9,dtype=np.int32)
z=[np.zeros(len(seq),np.uint8)]+[((seq>>(2*j))&3).astype(np.uint8) for j in range(9)]
T=[]
for u in range(5):
    word=np.zeros(len(seq),np.uint16)
    for v in range(5):
        if u!=v: word=4*word+(z[edges.index(tuple(sorted((u,v))))]^(u>v))
    T.append(lookup[word])
globalrows=np.unique(np.array(T).T,axis=0)
print("distinct global tuples of local matching patterns",len(globalrows),flush=True)

def assemble(ids):
    offsets=[]; off=0; G=nx.Graph()
    for i,j in ids:
        n,E=F[i];offsets.append(off);G.add_nodes_from(range(off,off+n))
        G.add_edges_from((off+a,off+b) for a,b in E);off+=n
    for u,v in edges:
        def port(x,y):
            i,j=ids[x];r=orders[j];k=y-(y>x)
            return offsets[x]+F[i][0]-4+r.index(k)
        G.add_edge(port(u,v),port(v,u))
    assert nx.is_connected(G) and all(d==3 for _,d in G.degree())
    return G
def full(G,q):
    X=lambda v,a:1+v*q+a
    C=[];bad=[t for t in I.product(range(q),repeat=3) if len(set(t))!=2]
    for v in G:
        C.append([X(v,a) for a in range(q)])
        C.extend([-X(v,a),-X(v,b)] for a,b in I.combinations(range(q),2))
        C.extend([-X(u,a) for u,a in zip(G[v],t)] for t in bad)
    for u,v in G.edges(): C.extend([-X(u,a),-X(v,a)] for a in range(q))
    with Solver(name='g4',bootstrap_with=C) as s:
        if not s.solve():return None
        m=set(s.get_model())
    c=[next(a for a in range(q) if X(v,a) in m) for v in range(len(G))]
    assert all(c[u]!=c[v] for u,v in G.edges()) and all(len({c[u] for u in G[v]})==2 for v in G)
    return c

for title,indices in [('all',range(len(F))),('planted',np.flatnonzero(planted))]:
    S={k for i in indices for k in tab[i] if k}
    minimal=[]
    for k in sorted(S,key=lambda k:(k.bit_count(),k)):
        if not any((k&m)==m for m in minimal):minimal.append(k)
    print(title,"distinct nonzero restricted relations",len(S),"minimal",len(minimal),
          "minimal size histogram",sorted(Counter(k.bit_count() for k in minimal).items()),flush=True)
    # A model picks one minimal ordered relation per slot and forbids at least
    # one pattern of every global row; UNSAT would certify every tuple in this pool.
    L=len(P);H=len(minimal)
    V=lambda i,j:1+i*L+j
    choose=lambda i,h:1+5*L+i*H+h
    C=[[V(i,int(j)) for i,j in enumerate(row)] for row in globalrows]
    for i in range(5):
        C.append([choose(i,h) for h in range(H)])
        for h,k in enumerate(minimal):
            C.extend([-choose(i,h),-V(i,j)] for j in range(L) if (k>>j)&1)
    with Solver(name='g4',bootstrap_with=C) as s:
        count=0;fails=0
        while count<256 and s.solve():
            m=set(s.get_model())
            hs=[next(h for h in range(H) if choose(i,h) in m) for i in range(5)]
            ids=[signatures[minimal[h]] for h in hs]
            G=assemble(ids);four=full(G,4)
            count+=1
            if four is None:
                five=full(G,5);fails+=1
                print("full four-failure",ids,"adjacency",[sorted(G[v]) for v in range(len(G))],
                      "full five",five,flush=True)
                if five is not None:break
            if four is None:
                s.add_clause([-choose(i,h) for i,h in enumerate(hs)])
            else:
                # The unrestricted witness's boundary pattern is shared by
                # every selected local table that accepts it, not just this tuple.
                off=0; accepts=[]
                for slot,(i,j) in enumerate(ids):
                    n,E=F[i]
                    own=[four[off+n-4+u] for u in range(4)]
                    ext=[four[next(v for v in G[off+n-4+u] if v<off or v>=off+n)] for u in range(4)]
                    r=orders[j]
                    pat=canon(tuple(own[r.index(k)] for k in range(4))+
                              tuple(ext[r.index(k)] for k in range(4)))
                    accepts.append(pat);off+=n
                # In the projected adversarial solver, equivalent matching tables
                # need not have identical unrestricted tables. Block for the
                # concrete stored representative of each minimal signature only.
                if count==1: print(title,"sample surviving restricted obstruction",ids,
                                   "full witness boundary",accepts,flush=True)
                if count==1: cache={}
                denials=[]
                for slot,p in enumerate(accepts):
                    if p not in cache:
                        good=[]
                        for h,k in enumerate(minimal):
                            fi,rj=signatures[k];n,E=F[fi];r=orders[rj]
                            pn=tuple(p[a] for a in r)+tuple(p[4+a] for a in r)
                            with Solver(name='g4',bootstrap_with=encode(n,E,4)) as loc:
                                if loc.solve(assumptions=[1+4*(n-4+t)+a for t,a in enumerate(pn)]):
                                    good.append(h)
                        cache[p]=set(good)
                    assert hs[slot] in cache[p]
                    denials.extend(choose(slot,h) for h in range(H) if h not in cache[p])
                # Exactly one selector is necessary for this positive disjunction.
                if count==1:
                    from pysat.card import CardEnc,EncType
                    top=5*L+5*H
                    for slot in range(5):
                        cc=CardEnc.atmost([choose(slot,h) for h in range(H)],1,top_id=top,encoding=EncType.seqcounter)
                        top=max(top,cc.nv);s.append_formula(cc.clauses)
                s.add_clause(denials)
        print(title,"unrestricted representative boxes blocked",count,"full four-failures",fails,
              "adversary exhausted",not s.solve(),flush=True)
```
