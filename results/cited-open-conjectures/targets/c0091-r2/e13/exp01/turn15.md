```python
# A single diamond in a bridgeless graph is still a large open shard.
# Shrink the diamond to w (preserving BOTH terminal colours), then make
# w cubic by joining it to an auxiliary incidence on a replacement H
# elsewhere. Test these order-lowering implications exactly, not by samples.
from collections import Counter, defaultdict
from functools import cache
from itertools import product, permutations
import numpy as np
import networkx as nx

K=range(4)
alphabet=[(p,a) for p in K for a in K if p!=a]
index={t:i for i,t in enumerate(alphabet)}
# Interpret (p,f) either as an actual inside colour f, or as the single
# forbidden inside colour f. The other two non-p colours form the list.
other=np.array([[index[p,b] for b in K if b not in (p,a)] for p,a in alphabet])
relabel=np.array([[index[s[p],s[a]] for p,a in alphabet] for s in permutations(K)])
def neighbourhood(R):
    for i in range(R.ndim):
        R=np.take(R,other[:,0],axis=i)|np.take(R,other[:,1],axis=i)
    return R

atlas={}
for G in nx.graph_atlas_g():
    if not len(G) or not nx.is_connected(G) or max(dict(G.degree()).values())>3:continue
    P=tuple(v for v in G for _ in range(3-G.degree(v)))
    if 2<=len(P)<=6:
        code=nx.to_graph6_bytes(G,header=False).strip().decode()
        atlas[code]=(G,P)

@cache
def relation(code,skip):
    G,ports=atlas[code]
    # skip=-1 gives the exact relation. Otherwise the auxiliary halfedge
    # at slot skip may have ANY proper exterior colour; forget that slot.
    I=tuple(i for i in range(len(ports)) if i!=skip)
    k=len(I); patterns=set()
    ns=[tuple(G[v]) for v in G]
    slots=[[i for i,v in enumerate(ports) if v==u] for u in G]
    for c in product(K,repeat=len(G)):
        if c[0] or tuple(dict.fromkeys(c))!=tuple(range(len(set(c)))):continue
        if any(c[u]==c[v] for u,v in G.edges):continue
        opts=[]
        for v in G:
            t={c[u] for u in ns[v]}
            poss=[w for w in product([a for a in K if a!=c[v]],repeat=len(slots[v]))
                  if len(t|set(w))==2]
            if not poss:break
            opts.append(poss)
        else:
            for t in product(*opts):
                p=[-1]*len(ports)
                for js,word in zip(slots,t):
                    for j,a in zip(js,word):p[j]=a
                patterns.add(tuple(index[p[j],c[ports[j]]] for j in I))
    R=np.zeros((12,)*k,dtype=bool)
    if patterns:
        t=np.array(sorted(patterns)).T
        for row in relabel:R[tuple(row[t])]=True
    return R

# Context domination can be tested on a single representative of every
# simultaneous colour orbit of an actual replacement state. Port orders
# are NOT identified unless the test itself gives the same answer.
@cache
def projected(code,skip):
    R=relation(code,skip)
    xs=np.array(np.nonzero(R)).T
    if not len(xs):return ()
    # The first proper boundary pair can always be renamed to (0,1).
    xs=xs[xs[:,0]==index[0,1]]
    # Remaining stabilizer swaps 2 and 3.
    flip=np.array([index[(p if p<2 else 5-p),(a if a<2 else 5-a)] for p,a in alphabet])
    powers=12**np.arange(xs.shape[1]-1,-1,-1)
    xs=xs[(xs@powers)<=(flip[xs]@powers)]
    return tuple(xs.T)

targets=[]
for code,(G,P) in atlas.items():
    if not 2<=len(P)<=5 or len(G)>7:continue
    # Focus on a cyclic patch, with at most five *distinct exterior*
    # sites required. Inside ports need not be distinct.
    if G.number_of_edges()>=len(G) and len(G)>=3:targets.append(code)
hits=Counter();examples={}
for code in targets:
    G,P=atlas[code];k=len(P)
    R=relation(code,-1)
    if not R.any():continue
    # A bad actual state is one that lies in at least one outside context
    # that cannot be extended across the target patch.
    bad=neighbourhood(~neighbourhood(R))
    found=[]
    for hc,(H,Q) in atlas.items():
        nnew=26-(4+len(G))+(1+len(H))
        if len(Q)!=k+1 or nnew not in (18,20,22,24):continue
        for j in range(len(Q)):
            if Q.index(Q[j])!=j:continue
            X=projected(hc,j)
            if not X:continue
            actual=Q[:j]+Q[j+1:]
            orders=set()
            for perm in permutations(range(k)):
                ordered=tuple(actual[i] for i in perm)
                if ordered in orders:continue
                orders.add(ordered)
                if not bad[tuple(X[i] for i in perm)].any():
                    found.append((nnew,bool(list(nx.bridges(H))),hc,Q[j],ordered))
    if found:
        for nnew in sorted({h[0] for h in found}):hits[k,len(G),nnew]+=1
        # Prefer order 24 (all FF-free pass) and bridgeless internal H.
        best=min(found,key=lambda h:(h[0]!=24,h[1],h[0]!=20,h))
        examples[code]=best
        print("target",code,"ordered terminals",P,
              "=> reduced order, H has bridge, H graph6, auxiliary vertex, ordered terminals:",
              best,flush=True)
print("cyclic target isotypes tested:",len(targets),
      "with nonvacuous sufficient replacement:",len(examples))
print("hits by (cut size, target order, reduced order):",dict(sorted(hits.items())))
print("simple cycle targets:",[(code,len(atlas[code][0]),examples.get(code))
      for code in targets if set(dict(atlas[code][0].degree()).values())=={2}])
```
