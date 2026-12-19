```python
from math import comb
from functools import cache
from collections import Counter
import numpy as np
import networkx as nx
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

@cache
def kat(d,t):
    m = d - (d-t)%2
    return (1 << (d-m))*sum(comb(m,i) for i in range((m+t)//2,m+1))

@cache
def product(n,p,q):
    return max(kat(d,p)*kat(n-d,q) for d in range(p,n-q+1))

@cache
def bins(d,c):
    return [(v,comb(d,v) if v<c else sum(comb(d,i) for i in range(v,d+1)))
            for v in range(min(c,d)+1)]

def graph(p,q,a,k,b):
    L,R,wl,wr = [],[],[],[]
    for x,wx in bins(a,(a+k+p+1)//2):
        for j in range(k+1):
            for y,wy in bins(b,(b+k+q+1)//2):
                w = wx*comb(k,j)*wy
                if 2*(x+j)>=a+k+p and 2*y>=b+q-1:
                    L.append((x,j,y)); wl.append(w)
                if 2*x>=a+p-1 and 2*(y+k-j)>=b+k+q:
                    R.append((x,j,y)); wr.append(w)
    if not L or not R:
        return L,R,wl,wr,np.zeros((len(L),len(R)),dtype=bool)
    x,j,y = (np.array(L,dtype=np.int16).T[:,:,None] +
             np.array(R,dtype=np.int16).T[:,None,:])
    I = np.maximum(0,x-a)+np.maximum(0,j-k)+np.maximum(0,b-y)
    O = np.maximum(0,a-x)+np.maximum(0,k-j)+np.maximum(0,y-b)
    return L,R,wl,wr,(I<p)|(O<q)

def groups(bad):
    groups = {}
    for i,packed in enumerate(np.packbits(bad,axis=1)):
        groups.setdefault(packed.tobytes(),[]).append(i)
    return [g for g in groups.values() if bad[g[0]].any()]

# A small independently reproducible dual certificate for the focal cut.
# The same labels index the right classes after reflection (x,j,y)->(y,3-j,x).
L,R,wl,wr,bad = graph(2,2,31,3,31)
lg = groups(bad)
ridx = {v:i for i,v in enumerate(R)}
rg = [[ridx[(L[i][2],3-L[i][1],L[i][0])] for i in g] for g in lg]
assert sorted(sorted(g) for g in rg)==sorted(sorted(g) for g in groups(bad.T))
W = [sum(wl[i] for i in g) for g in lg]
assert W == [sum(wr[i] for i in g) for g in rg]
H = bad[np.ix_([g[0] for g in lg],[g[0] for g in rg])]
G = nx.DiGraph()
m = len(W)
for i,w in enumerate(W):
    G.add_edge("s",i,capacity=w)
    G.add_edge(m+i,"t",capacity=w)
for i,j in zip(*H.nonzero()):
    G.add_edge(int(i),m+int(j),capacity=sum(W)+1)
flow,F = nx.maximum_flow(G,"s","t")
assert flow==sum(W)
print("Target classes (id, least left profile, weight, neighbor ids, positive dual loads):")
for i in range(m):
    loads = [(j,F[i].get(m+j,0)) for j in range(m) if F[i].get(m+j,0)>0]
    assert sum(w for j,w in loads)==W[i]
    print(i,L[lg[i][0]],W[i],np.flatnonzero(H[i]).tolist(),loads)
print("Target saturated dual total",flow,flush=True)

# Exhaust every shared-block size, including k larger than both outside blocks.
# Here n<=30, so individual capacities and the total possible flow fit in int32.
for n in (29,30):
    for p,q in ((2,2),(2,5),(4,7)):
        counts = Counter()
        best = product(n,p,q)
        closest = None
        mixed_best = None
        ties = []
        for k in range(1,n):
            top = (n-1-k)//2 if p==q else n-1-k
            for a in range(top+1):
                b = n-1-a-k
                L,R,wl,wr,bad = graph(p,q,a,k,b)
                total = sum(wl)+sum(wr)
                lg,rg = groups(bad),groups(bad.T)
                cut = one_side = 0
                A,B = len(lg),len(rg)
                if A:
                    lw = [sum(wl[i] for i in g) for g in lg]
                    rw = [sum(wr[i] for i in g) for g in rg]
                    one_side = min(sum(lw),sum(rw))
                    ii,jj = bad[np.ix_([g[0] for g in lg],[g[0] for g in rg])].nonzero()
                    s,t = A+B,A+B+1
                    cap = coo_matrix((np.r_[lw,rw,np.full(len(ii),total+1,dtype=np.int64)],
                                      (np.r_[np.full(A,s),np.arange(A,A+B),ii],
                                       np.r_[np.arange(A),np.full(B,t),A+jj])),
                                     shape=(t+1,t+1)).tocsr()
                    cut = int(maximum_flow(cap,s,t).flow_value)
                    assert 0<=cut<=one_side
                gap = total-cut-best
                counts["win" if gap>0 else "tie" if gap==0 else "loss"] += 1
                if gap==0:
                    ties.append((a,k,b))
                if cut<one_side:
                    counts["strictly_mixed"] += 1
                    item = (gap,one_side-cut,(a,k,b))
                    mixed_best = item if mixed_best is None else max(mixed_best,item)
                if k>=2:
                    item = (gap,(a,k,b))
                    closest = item if closest is None else max(closest,item)
                if gap>0:
                    s,t = A+B,A+B+1
                    nxcap = nx.DiGraph()
                    for i,j,w in zip(cap.tocoo().row,cap.tocoo().col,cap.tocoo().data):
                        nxcap.add_edge(int(i),int(j),capacity=int(w))
                    value,(src,snk) = nx.minimum_cut(nxcap,s,t)
                    assert value == cut
                    dl = {i for h,g in enumerate(lg) if h in snk for i in g}
                    dr = {i for h,g in enumerate(rg) if A+h in src for i in g}
                    keep0 = [u for i,u in enumerate(L) if i not in dl]
                    keep1 = [v for i,v in enumerate(R) if i not in dr]
                    assert not bad[np.ix_([i for i in range(len(L)) if i not in dl],
                                         [i for i in range(len(R)) if i not in dr])].any()
                    print("WIN p,q,a,k,b",p,q,a,k,b,"size",total-cut,"product",best,
                          "retained capped profiles",keep0,keep1,flush=True)
                    raise SystemExit
        print("n,p,q",n,p,q,"product",best,"counts",dict(counts),"ties",ties,
              "best k>=2 (gap,split)",closest,"best strictly mixed",mixed_best,flush=True)
```
