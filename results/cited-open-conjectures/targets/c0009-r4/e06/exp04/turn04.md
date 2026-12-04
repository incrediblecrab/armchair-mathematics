```python
from itertools import product, combinations_with_replacement
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
from time import monotonic
import networkx as nx

def comp(n, k):
    if k == 1:
        if n >= 1:
            yield (n,)
    else:
        for i in range(1, n-k+2):
            for r in comp(n-i, k-1):
                yield (i,)+r

P = [tuple((a+d*i)%5 for i in range(5)) for a in range(5) for d in (-1,1)]
def skeletons(n,D,e,budget,S):
    for t in comp(n-e,5):
        nt = [t[(i-1)%5]+t[(i+1)%5] for i in range(5)]
        if max(nt)>D or t!=min(tuple(t[i] for i in p) for p in P):
            continue
        stab = [p for p in P if tuple(t[i] for i in p)==t]
        for anchors in combinations_with_replacement(range(-1,5), e):
            B=e+anchors.count(-1)
            if B>budget: continue
            h=tuple(anchors.count(i) for i in range(5))
            if h!=min(tuple(h[i] for i in p) for p in stab): continue
            d=tuple(D-nt[i]-h[i] for i in range(5))
            if min(d)<0: continue
            # Choose a pentagon minimizing B, i.e. maximizing its degree sum.
            # Replacing p_i by ANY ordinary vertex of type i gives a pentagon.
            # Consequently each of its t_i vertices costs at least d_i deficit.
            cost=sum(t[i]*d[i] for i in range(5))
            if cost<=S:
                yield t,anchors,d,B,cost

for n,D,S,b in [(25,10,10,5),(22,9,16,9)]:
    for e in range(2,(b if n==25 else 3)+1):
        H=Counter((B,cost) for _,_,_,B,cost in skeletons(n,D,e,b,S))
        print("optimal-pentagon skeletons",n,e,"by (weighted exceptions, min deficit)",
              sorted(H.items()),flush=True)

# Generate all two-exception saturations at 25 for a globally
# minimum-cost pentagon. No assumption on the edge between the exceptions.
# Each part retains a distinguished pentagon vertex; remaining vertices
# are false twins until distinguished by their exceptional incidences.
N,D,S=25,10,10
emin=comb(N-D+1,2)
@lru_cache(None)
def options(size,allowed,anchor_mask):
    if anchor_mask not in allowed: return ()
    out=[]
    for a in combinations_with_replacement(allowed,size-1):
        v=tuple(sorted(a+(anchor_mask,)))
        out.append((v,tuple(v.count(i) for i in range(4))))
    return tuple(out)

def minpent(Q,w):
    # A pentagon cannot use two false twins in a triangle-free graph.
    deg=[sum(w[j] for j in Q[i]) for i in range(len(Q))]
    best=-1
    for a in Q:
        for b in Q[a]:
            if b<=a:continue
            for c in Q[b]:
                if c<=a:continue
                for d in Q[c]:
                    if d<=a or d==b:continue
                    for e in Q[d]:
                        if e>b and Q.has_edge(e,a):
                            best=max(best,deg[a]+deg[b]+deg[c]+deg[d]+deg[e])
    return 2*N-best

start=monotonic()
stats=Counter()
representatives=defaultdict(list)
records=[]
for t,anchors,d,B,cost in skeletons(N,D,2,5,S):
    for edge in (0,1):
        if edge and anchors[0]==anchors[1]>=0:continue
        opts=[]
        for i in range(5):
            allowed=tuple(m for m in range(4) if not(edge and m==3)
                    and all(not(m>>k&1) or a==-1 or (i-a)%5 not in (1,4)
                            for k,a in enumerate(anchors)))
            anchor_mask=sum((a==i)<<k for k,a in enumerate(anchors))
            opts.append(options(t[i],allowed,anchor_mask))
        base=sum(t[i]*t[(i+1)%5] for i in range(5))
        cap=base+2*D-edge-emin
        if cap<0:continue
        # Include the potential deficit of each exception in the edge cap:
        # blue size = base - blocked + 2D - edge - delta_z0 - delta_z1.
        order=sorted(range(5),key=lambda i:len(opts[i]))
        chosen=[None]*5
        blocked_cache={}
        def block(v,w):
            k=(v,w)
            if k not in blocked_cache:
                blocked_cache[k]=v[1]*(w[1]+w[3])+v[2]*(w[2]+w[3])+v[3]*sum(w[1:])
            return blocked_cache[k]
        def rec(j,m0,m1,loss):
            if max(m0,m1)+edge>D or loss>cap:return
            if j<5:
                i=order[j]
                for _,v in opts[i]:
                    extra=sum(block(v,chosen[k]) for k in ((i-1)%5,(i+1)%5)
                              if chosen[k] is not None)
                    if loss+extra>cap:continue
                    # An exception plus the unmarked vertices of any pair
                    # of nonconsecutive ordinary types is independent.
                    if any(1+v[0]+v[h]+chosen[k][0]+chosen[k][h]>D
                           for k in ((i-2)%5,(i+2)%5) if chosen[k] is not None
                           for h in (1,2)):continue
                    chosen[i]=v
                    rec(j+1,m0+v[1]+v[3],m1+v[2]+v[3],loss+extra)
                    chosen[i]=None
                return
            dz=2*D-m0-m1-2*edge
            if cost+dz>S or loss+dz>cap:return
            for i,v in enumerate(chosen):
                left,right=chosen[(i-1)%5],chosen[(i+1)%5]
                for mask in (1,2,3):
                    if v[mask] and mask.bit_count()-sum(
                        left[m]+right[m] for m in (1,2,3) if m&mask)>anchors.count(i):
                        return
            stats["degree/edge candidates"]+=1
            types=[(i,m) for i,v in enumerate(chosen) for m in range(4) if v[m]]
            w=[chosen[i][m] for i,m in types]+[1,1]
            T=len(types)
            Q=nx.Graph()
            Q.add_nodes_from(range(T+2))
            for u,(i,m) in enumerate(types):
                for v,(k,l) in enumerate(types[:u]):
                    if (i-k)%5 in (1,4) and not(m&l):Q.add_edge(u,v)
                for k in range(2):
                    if m>>k&1:Q.add_edge(u,T+k)
            if edge:Q.add_edge(T,T+1)
            # Maximality includes saturation of every exceptional incidence.
            if any(not (Q[u].keys() & Q[v].keys()) for u,v in nx.non_edges(Q)):return
            if any(sum(w[i] for i in c)>D for c in nx.find_cliques(nx.complement(Q))):return
            if minpent(Q,w)!=B:return
            stats["maximal optimal signatures"]+=1
            twins=defaultdict(list)
            for i in Q:twins[frozenset(Q[i])].append(i)
            H=nx.Graph()
            gr=list(twins.values())
            for i,c in enumerate(gr):
                H.add_node(i,w=sum(w[v] for v in c))
                for k in range(i):
                    if Q.has_edge(c[0],gr[k][0]):H.add_edge(i,k)
            key=(B,len(H),base-loss+m0+m1+edge,
                 tuple(sorted((H.degree(v),H.nodes[v]["w"]) for v in H)))
            if any(nx.is_isomorphic(H,J,node_match=lambda x,y:x["w"]==y["w"])
                   for J in representatives[key]):return
            representatives[key].append(H)
            # General-purpose, directly reproducible order-search inputs.
            ww=tuple(H.nodes[i]["w"] for i in H)
            red=tuple(sum((not H.has_edge(i,k))<<k for k in H) for i in H)
            records.append((B,key[2],ww,red))
        rec(0,0,0,0)
print("25 two exceptions",dict(stats),"weighted isomorphism classes",
      sorted(Counter((a,b) for a,b,_,_ in records).items()),
      "seconds",round(monotonic()-start,2),flush=True)
# Compact transport if the next interpreter starts with an empty workspace.
import json,zlib,base64
blob=base64.b85encode(zlib.compress(json.dumps(records,separators=(',',':')).encode(),9))
print("records zlib/base85:",blob.decode(),flush=True)
```
