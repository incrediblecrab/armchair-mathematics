```python
from math import comb
from itertools import combinations
from functools import cache
from collections import Counter
import networkx as nx
import numpy as np

@cache
def L(d,h):
    return sum(comb(d,k) for k in range(min(d,h)+1))

@cache
def K(t,e):
    return (1 << (e%2))*L(t+2*(e//2),e//2)

@cache
def M(p,q,s):
    return max(K(p,e)*K(q,s-e) for e in range(s+1))

# Independently verify the lower-slack maxima used at every anchor.
# Allow saturation: for fixed prefix and suffix cliques, just take both
# largest caps on each common trace. No local cap tradeoff is necessary.
verified={}
for s in (2,4,6):
    d=1<<s
    r=s//2
    pr=[[(u&((1<<j)-1)).bit_count() for j in range(s+1)] for u in range(d)]
    H=[[max(pr[u][j]+pr[v][j]-j for j in range(s+1)) for v in range(d)] for u in range(d)]
    rc=[sum((1-((u>>j)&1))<<(s-1-j) for j in range(s)) for u in range(d)]
    assert all(H[rc[u]][rc[v]]==s-u.bit_count()-v.bit_count()+H[u][v]
               for u in range(d) for v in range(d))
    V=[(u,a) for u in range(d) for a in range(r+1) if 2*a<=H[u][u]]
    G=nx.Graph()
    G.add_nodes_from(V)
    G.add_edges_from(((u,a),(v,b)) for (u,a),(v,b) in combinations(V,2) if a+b<=H[u][v])
    cat=[]
    for clique in nx.find_cliques(G):
        cap=[-1]*d
        for u,a in clique:
            cap[u]=max(cap[u],a)
        cat.append(cap)
    C=np.asarray(cat,dtype=np.int64)
    hist=set()
    for cap in C:
        a=np.broadcast_to(cap,C.shape)
        b=C[:,rc]
        valid=(a>=0)&(b>=0)
        code=np.where(valid,1+(r+1)*a+b,0)
        offsets=np.arange(len(C))[:,None]*((r+1)**2+1)
        h=np.bincount((code+offsets).ravel(),minlength=len(C)*((r+1)**2+1))
        hist.update(tuple(row) for row in h.reshape(len(C),-1)[:,1:].tolist())
    T=np.asarray(sorted(hist),dtype=np.int64)
    ij=[(a,b) for a in range(r+1) for b in range(r+1)]
    assert all(not T[:,i].any() for i,(a,b) in enumerate(ij) if a+b>r)
    pq=[(p,q) for p in range(1,46) for q in range(1,p+1)]
    W=np.asarray([[L(p,a)*L(q,b) for a,b in ij] for p,q in pq],dtype=np.int64)
    assert d*int(W.max())<2**63
    for off in range(0,len(pq),40):
        maxima=(T@W[off:off+40].T).max(axis=0).tolist()
        for (p,q),value in zip(pq[off:off+40],maxima):
            assert value==M(p,q,s),(p,q,s,value,M(p,q,s))
            verified[s,p,q]=verified[s,q,p]=value
    print("slack, prefix vertices/edges/maximal cliques, ordered pairs, distinct histograms, parameter pairs:",
          s,len(G),G.number_of_edges(),len(C),len(C)**2,len(T),len(pq),flush=True)

# Re-run propagation using only these independently enumerated lower
# maxima, the one-axis theorem (1.1), and the 17 exact layer searches.
seed={(2,2):480,(3,2):647,(3,3):820,(4,2):868,(4,3):1040,
      (5,2):1130,(4,4):1303,(5,3):1352,(6,2):1456,(5,5):1956,
      (6,4):1993,(7,5):2814,(9,3):3120,(9,6):4596,(14,4):8108,
      (12,8):8888,(18,12):24267}
D={}
ij=[(k-j,j) for k in range(4) for j in range(k+1)]
for i,j in reversed(ij[1:]):
    k=i+j
    for x in range(1,40):
        for y in range(1,40):
            u=verified[8-2*k,x+2*i,y+2*j]
            if x>1:
                u=min(u,D[i,j,x-1,y]+(D[i+1,j,x-1,y] if k<3 else 0))
            if y>1:
                u=min(u,D[i,j,x,y-1]+(D[i,j+1,x,y-1] if k<3 else 0))
            D[i,j,x,y]=u
bounds=[256]+[D[i,j,1,1] for i,j in ij[1:]]
print("anchor upper bounds:",bounds)
S={}
ties=[]
closest=None
for total in range(2,79):
    for p in range((total+1)//2,min(39,total-1)+1):
        q=total-p
        m=M(p,q,8)
        if q==1:
            upper=m
        else:
            upper=min(S[p-1,q]+D[1,0,p-1,q],S[p,q-1]+D[0,1,p,q-1])
        upper=min(upper,seed.get((p,q),upper))
        S[p,q]=S[q,p]=upper
        assert upper<=m
        if q>1:
            if upper==m:
                ties.append((p,q,m))
            else:
                closest=min(closest or (m-upper,p,q,m,upper),(m-upper,p,q,m,upper))
print("off-axis upper-bound ties in box:",ties)
print("closest strictly certified off-axis margin in box (gap,p,q,M,upper):",closest)
```

