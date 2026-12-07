```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
from time import monotonic
import networkx as nx

# Audit the degree-18 dependency at 212. Cut at a 12-vertex common
# red side U inside W=N_red(p), rather than guessing a global order.
# T consists of F=W\U, H=V\(W+p), and p. Record each T-vertex's
# number of BLUE neighbours in U. Keep all structurally distinct
# weighted 13-sets; the labels are not their ordered positions.
def f(n):
    return comb(n-4,2) if n>=6 else 0

V=range(6)
P=list(combinations(V,2))
SS=[tuple(i for i in V if s>>i&1) for s in range(64)]
pairs={q:j for j,q in enumerate(P)}
def graphdata(m):
    adj=[0]*6
    for j,(a,b) in enumerate(P):
        if m>>j&1:adj[a]|=1<<b;adj[b]|=1<<a
    es=[sum(m>>pairs[q]&1 for q in combinations(S,2)) for S in SS]
    return adj,es
atlas=[]
for g in nx.graph_atlas_g():
    if len(g)==6:
        m=sum(1<<pairs[tuple(sorted(q))] for q in g.edges)
        adj,es=graphdata(m)
        aut=[tuple(p[i] for i in V) for p in nx.isomorphism.GraphMatcher(g,g).isomorphisms_iter()]
        atlas.append((m,adj,es,aut))

# First enumerate F and the miss counts t from F into U, modulo
# permutations. W is K4-free with maximum red degree <=12.
perm=list(permutations(V))
cores=defaultdict(set)
for m,adj,es,aut in atlas:
    if any(len(S)==4 and e==6 for S,e in zip(SS,es)) or m==0:continue
    deg=tuple(a.bit_count() for a in adj)
    z=m.bit_count()
    for w in (94,95):
        for u in (28,29):
            extra=72+u-w-z
            if extra<0:continue
            for q in combinations_with_replacement(V,extra):
                t=tuple(deg[i]+q.count(i) for i in V)
                if any(tuple(t[p[i]] for i in V)<t for p in aut):continue
                valid=True
                for k,S in enumerate(SS):
                    e=es[k];h=len(S)
                    if u+12*h+e-sum(t[i] for i in S)<f(12+h):
                        valid=False;break
                    if h not in (2,3) or e!=comb(h,2):continue
                    common=sum((adj[i]&k)==k for i in V if not k>>i&1)
                    if sum(t[i] for i in S)<12-{2:5,3:0}[h]+common:
                        valid=False;break
                if valid:
                    cores[w].add((u,m,t))
print("weighted F-core orbits", {w:len(v) for w,v in cores.items()},flush=True)

# Labelled copies allow us to attach each sorted F-row sequence without
# assuming an ordering on vertices of equal weights or an alignment
# between two separately canonicalized graphs.
LC={}
for w,C in cores.items():
    cats=defaultdict(set)
    for u,m,t in C:
        for p in perm:
            M=sum(1<<pairs[tuple(sorted((p[a],p[b])))] for j,(a,b) in enumerate(P) if m>>j&1)
            T=[0]*6
            for a in V:T[p[a]]=t[a]
            cats[M].add((u,tuple(T)))
    LC[w]=cats
print("labelled F topologies, weighted copies",
      {w:(len(C),sum(map(len,C.values()))) for w,C in LC.items()},flush=True)

profiles=[]
for hm,adj,es,aut in atlas:
    z=hm.bit_count()
    if any(len(S)==5 and e in (0,10) for S,e in zip(SS,es)):continue
    cs=[]
    for sm,S in enumerate(SS):
        if 2<=len(S)<=4 and es[sm]==comb(len(S),2):
            c=sum((m&sm)==sm for i,m in enumerate(adj) if not sm>>i&1)
            cs.append((sm,{2:12,3:5,4:0}[len(S)]-c))
    for w in range(91,96):
        extra=w-86-z
        if extra<0:continue
        for q in combinations_with_replacement(V,extra):
            x=tuple(adj[i].bit_count()+q.count(i) for i in V)
            if any(tuple(x[p[i]] for i in V)<x for p in aut):continue
            if any(sum(x[i] for i in SS[sm])<18-cap for sm,cap in cs):continue
            if any(w+es[k]+18*len(S)-sum(x[i] for i in S)<max(f(18+len(S)),f(19+len(S))-18)
                   for k,S in enumerate(SS)):continue
            profiles.append((w,hm,x,cs))
assert len(profiles)==38

def projections(w,hm,x,cs):
    edges=[q for j,q in enumerate(P) if hm>>j&1]
    order=sorted(V,key=lambda a:(-sum(a in q and sum(x[i] for i in q)==6 for q in edges),
                                 -sum(a in q for q in edges),a))
    FS=set()
    def rec(j,L,used):
        if j==6:
            masks=tuple(sorted(m for m,n in L for _ in range(n)))
            s,sm=max((sum(not(m&sm) for m in masks),sm) for sm,cap in cs if sm.bit_count()==2)
            if s!=12:
                FS.add(("OPEN",s));return
            FS.add(tuple(m for m in masks if m&sm))
            return
        a=order[j];bit=1<<a;T=used|bit
        need=[(m,c) for m,c in cs if m&T==m and m&bit]
        def split(i,k,B,remaining):
            if i==len(L):
                if k or any(sum(n for u,n in B if not u&m)>c for m,c in need):return
                rec(j+1,B,T);return
            m,n=L[i];remaining-=n
            for v in range(max(0,k-remaining),min(k,n)+1):
                split(i+1,k-v,B+([(m,n-v)] if n>v else [])+([(m|bit,v)] if v else []),remaining)
        split(0,x[a],[],18)
    rec(0,[(0,18)],0)
    return FS

# For each unweighted T, check density on every subset, no red K5 or
# blue K6, and the common-side constraints on every red clique. The
# last test uses the actual common T-neighbours, not just clique size.
@lru_cache(maxsize=16384)
def tests(hm,fm,F):
    T=[0]*13
    def red(a,b):
        T[a]|=1<<b;T[b]|=1<<a
    for j,(a,b) in enumerate(P):
        if hm>>j&1:red(6+a,6+b)
        if fm>>j&1:red(a,b)
    for a,m in enumerate(F):
        red(a,12)
        for b in V:
            if not m>>b&1:red(a,6+b)
    # The whole-set and clique tests are deliberately done before
    # allocating an 8192-entry density table.
    if sum(v.bit_count() for v in T)<72:return None
    req=[]
    def grow(S,cand,common):
        k=len(S)
        if k>=5:return False
        if k:
            lb=12+common.bit_count()-{1:18,2:12,3:5,4:0}[k]
            if lb>0:req.append((S,lb))
        while cand:
            b=cand&-cand;cand^=b;i=b.bit_length()-1
            if not grow(S+(i,),cand&T[i],common&T[i]):return False
        return True
    if not grow((),8191,8191):return None
    # alpha(T)<=5, and e(T[S])>=f(|S|). Upper bound for the edge
    # deficit under vertex deletion: below six vertices no test needed.
    def check(S,e,last):
        n=S.bit_count()
        if e<f(n):return False
        if n<=6:return True
        for i in range(last,13):
            if S>>i&1 and not check(S^(1<<i),e-(T[i]&S).bit_count(),i+1):return False
        return True
    if not check(8191,sum(a.bit_count() for a in T)//2,0):return None
    # The 6-set density tests subsume the independent-set test.
    return tuple(sorted(req,key=lambda q:-q[1])),tuple(T)

def canon_graph(T,y):
    # Store a reproducible representative, deduplicated by a genuine
    # weight-preserving isomorphism test, not by a hash alone.
    G=nx.Graph()
    G.add_nodes_from((i,{"weight":a}) for i,a in enumerate(y))
    G.add_edges_from((a,b) for a,b in combinations(range(13),2) if T[a]>>b&1)
    return G
known=defaultdict(list)
stats=Counter();uncut=[]
start=monotonic()
for w,hm,x,cs in profiles:
    if monotonic()-start>245:
        print("profile cutoff before",w,hm,x,flush=True);break
    FS=projections(w,hm,x,cs)
    for F in FS:
        if F[0]=="OPEN":
            uncut.append((w,hm,x,F));continue
        assert len(F)==6
        yH=tuple(x[i]-sum(m>>i&1 for m in F) for i in V)
        assert min(yH)>=0
        # No full T or large-subset construction unless its density
        # could pass. These bounds do not depend on individual F edges.
        he=graphdata(hm)[1]
        lb=max(max(f(6+len(S)),f(7+len(S))-6)-he[k]
               -sum(len(S)-(m&k).bit_count() for m in F) for k,S in enumerate(SS))
        for fm,weights in LC[w].items():
            if fm.bit_count()<lb:continue
            data=tests(hm,fm,F)
            if data is None:continue
            req,T=data
            for u,t in weights:
                y=t+yH+(0,)
                if any(sum(y[i] for i in S)<b for S,b in req):continue
                stats["weighted labelled survivors"]+=1
                key=(u,tuple(sorted((T[i].bit_count(),y[i]) for i in range(13))))
                G=canon_graph(T,y)
                if any(nx.is_isomorphic(G,J,node_match=lambda a,b:a["weight"]==b["weight"])
                       for J,_,_ in known[key]):continue
                mask=sum(1<<k for k,(a,b) in enumerate(combinations(range(13),2)) if T[a]>>b&1)
                known[key].append((G,mask,y))
    stats["completed outer profiles"]+=1
    print("212 profile",w,hex(hm),x,"F projections",len(FS),
          "weighted 13-orbits so far",sum(map(len,known.values())),flush=True)
print("212 coverage",dict(stats),"cases without 12-side",uncut,flush=True)
print("13-set survivors: (edges in U, lex red mask on T, blue degrees into U)",
      sorted((key[0],hex(m),y) for key,vals in known.items() for _,m,y in vals)[:100],flush=True)
```
