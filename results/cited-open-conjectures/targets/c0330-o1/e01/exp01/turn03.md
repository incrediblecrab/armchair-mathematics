```python
from itertools import combinations, product, permutations
from collections import Counter
import networkx as nx
import numpy as np

# Bound q for arbitrary (not necessarily symmetric) matching and core masks.
# Use necessary clique conditions first; a surviving degree profile is NOT a host.
shapes = [g for g in nx.graph_atlas_g() if len(g)==5]
pc = [i.bit_count() for i in range(32)]
types = sorted(((a,b) for a in range(32) for b in range(a,32) if a or b),
               key=lambda z: (pc[z[0]]+pc[z[1]],z))
cost = np.array([pc[a]+pc[b] for a,b in types],dtype=np.int16)
summary=Counter()
largest=[]
global_max=0

for G in shapes:
    N=[sum(1<<int(y) for y in G[x]) for x in range(5)]
    b=G.number_of_edges()
    cl=[z for z in range(32) if all((z&~(N[x]|1<<x))==0 for x in range(5) if z>>x&1)]
    lim=[2+max(pc[z] for z in cl if z&~N[x]==0) for x in range(5)]
    autos=[p for p in permutations(range(5)) if all(G.has_edge(i,j)==G.has_edge(p[i],p[j])
                                                      for i,j in combinations(range(5),2))]
    R=np.array([r for r in product(*(range(v+1) for v in lim))
                if sum(r)>=4 and sum(r)+3-b>=1
                and all(r<=tuple(r[i] for i in p) for p in autos)],dtype=np.int16)
    if not len(R):
        continue
    nr=len(R)
    M=R.sum(axis=1)
    budget=M+3-b
    # r[x] is the number of core vertices missed by x. Every reduced core
    # vertex is missed somewhere, so there are at least max(4,max r) distinct misses.
    min_s=np.maximum(4,R.max(axis=1))
    umin=[]
    rmax=[]
    for t in range(32):
        ins=[i for i in range(5) if t>>i&1]
        outs=[i for i in range(5) if not t>>i&1]
        mx=R[:,ins].max(axis=1) if ins else np.zeros(nr,dtype=np.int16)
        rmax.append(mx)
        umin.append(np.maximum(mx,min_s-(R[:,outs].sum(axis=1) if outs else 0)))

    # table(base, eligible X, number of extra matching vertices, core_test):
    # Could a common s-clique use some Z among eligible X? All used core
    # vertices must avoid the union of missing sets on base U Z.
    cache={}
    def tab(base,elig,h,ct=False):
        key=base,elig,h,ct
        if key not in cache:
            good=np.zeros(nr,dtype=bool)
            for z in cl:
                if z&~elig:
                    continue
                ok=umin[base|z]<=pc[z]+h
                # For a missing edge c-x, c is in D_x but in none of the D_z.
                if ct and z:
                    ok=ok & (1+rmax[z]<=pc[z]+h)
                good |= ok
            cache[key]=good
        return cache[key]

    Q=np.ones((len(types),nr),dtype=bool)
    for i,(a,bb) in enumerate(types):
        for v,w in ((a,bb),(bb,a)):
            for x in range(5):
                if v>>x&1:
                    continue
                ok=tab(1<<x,N[x]&v,0)
                if w>>x&1:
                    ok=ok | tab(1<<x,N[x]&v&w,1)
                Q[i] &= ok
        # The core together with this pair is a clique D of size s+2.
        # Two exceptional vertices each missing <=1 vertex of D already
        # form the path endpoints unless their missing singletons coincide.
        for x,y in combinations(range(5),2):
            ex=(1-(a>>x&1))+2*(1-(bb>>x&1))
            ey=(1-(a>>y&1))+2*(1-(bb>>y&1))
            nxmiss=R[:,x]+pc[ex]
            nymiss=R[:,y]+pc[ey]
            can_coincide=((ex==ey) & (nxmiss==1) & (nymiss==1))
            Q[i] &= ~((nxmiss<=1)&(nymiss<=1)&~can_coincide)

    cheap=np.min(np.where(Q,cost[:,None],99),axis=0)
    # Each missing core-X edge and each missing X-X edge needs its own
    # common clique, using at most one matching pair. Bound the minimum
    # cost of some pair that permits each obligation.
    expensive=cheap.copy()
    obligations=[(1<<x,N[x],True,R[:,x]>0) for x in range(5)]
    obligations += [(1<<x|1<<y,N[x]&N[y],False,np.ones(nr,dtype=bool))
                    for x,y in combinations(range(5),2) if not (N[x]>>y&1)]
    for base,elig,ct,needed in obligations:
        no_pair=tab(base,elig,0,ct)
        need=needed & ~no_pair
        if not need.any():
            continue
        best=np.full(nr,99,dtype=np.int16)
        for i,(a,bb) in enumerate(types):
            if (a&base)!=base and (bb&base)!=base:
                continue
            ok=np.zeros(nr,dtype=bool)
            if (a&base)==base:
                ok |= tab(base,elig&a,1,ct)
            if (bb&base)==base:
                ok |= tab(base,elig&bb,1,ct)
            if ((a&bb)&base)==base:
                ok |= tab(base,elig&a&bb,2,ct)
            best=np.where(Q[i]&ok,np.minimum(best,cost[i]),best)
        expensive=np.where(need,np.maximum(expensive,best),expensive)
    ub=np.maximum(0,1+(budget-expensive)//cheap)
    ub=np.where((cheap==99)|(expensive==99),0,ub)
    summary.update(map(int,ub))
    mx=int(ub.max())
    if mx>global_max:
        global_max=mx
        largest=[]
    if mx==global_max:
        for j in np.flatnonzero(ub==mx):
            largest.append((list(G.edges()),R[j].tolist(),int(budget[j]),int(cheap[j]),int(expensive[j])))
print("All 34 X shapes, no row/column symmetry assumed in host. Orbit profiles by upper bound on q:",
      dict(sorted(summary.items())))
print("Maximum q not excluded:",global_max,"number of maximizing profiles:",len(largest))
print("First maximizing profiles (X edges,r,L budget,min pair cost,max obligatory cost):",largest[:15])
```
