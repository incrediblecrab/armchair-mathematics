```python
from math import comb
from functools import cache
from collections import Counter
import numpy as np
import networkx as nx

@cache
def kat(d,t):
    if d < t:
        return 0
    m = d - (d-t)%2
    return sum(comb(m,i) for i in range((m+t)//2,m+1)) << (d-m)

@cache
def product_bound(n,p,q):
    return max(kat(d,p)*kat(n-d,q) for d in range(p,n-q+1))

@cache
def bins(d,c):
    return [(v,comb(d,v) if v<c else sum(comb(d,i) for i in range(v,d+1)))
            for v in range(min(c,d)+1)]

def twins(matrix, weights):
    groups = {}
    reps, totals, labels = [], [], []
    for i, row in enumerate(np.packbits(matrix,axis=1)):
        key = row.tobytes()
        if key not in groups:
            groups[key] = len(reps)
            reps.append(i)
            totals.append(0)
        g = groups[key]
        totals[g] += weights[i]
        labels.append(g)
    return reps,totals,labels

def solve(n,p,q,a,k):
    b = n-1-a-k
    L,R = [],[]
    wl,wr = [],[]
    for x,wx in bins(a,(a+k+p+1)//2):
        for y,wy in bins(b,(b+k+q+1)//2):
            for j in range(k+1):
                w = wx*wy*comb(k,j)
                if 2*(x+j)>=a+k+p and 2*y>=b+q-1:
                    L.append((x,j,y)); wl.append(w)
                if 2*x>=a+p-1 and 2*(y+k-j)>=b+k+q:
                    R.append((x,j,y)); wr.append(w)
    total = sum(wl)+sum(wr)
    if not L or not R:
        return total,0
    # numpy computes only small occupancy sums; all weights and flows are Python ints.
    x,j,y = np.array(L).T[:,:,None] + np.array(R).T[:,None,:]
    I = np.maximum(0,x-a)+np.maximum(0,j-k)+np.maximum(0,b-y)
    O = np.maximum(0,a-x)+np.maximum(0,k-j)+np.maximum(0,y-b)
    bad = (I<p) | (O<q)
    li,lw,lg = twins(bad,wl)
    ri,rw,rg = twins(bad.T,wr)
    bad = bad[np.ix_(li,ri)]
    left_cost = sum(w for w,row in zip(lw,bad) if row.any())
    right_cost = sum(w for w,col in zip(rw,bad.T) if col.any())
    if not left_cost:
        return total,0

    G = nx.DiGraph()
    s,t = -1,-2
    nr = len(lw)
    for i,w in enumerate(lw):
        G.add_edge(s,i,capacity=w)
    for h,w in enumerate(rw):
        G.add_edge(nr+h,t,capacity=w)
    for i,h in zip(*bad.nonzero()):
        G.add_edge(int(i),nr+int(h),capacity=total+1)
    cut,(A,B) = nx.minimum_cut(G,s,t)
    keep0 = [u for u,g in zip(L,lg) if g in A]
    keep1 = [v for v,g in zip(R,rg) if nr+g in B]
    assert cut == sum(w for g,w in enumerate(lw) if g in B) + sum(
        w for h,w in enumerate(rw) if nr+h in A)
    assert not any(bad[i,h] for i in range(nr) if i in A
                   for h in range(len(rw)) if nr+h in B)
    if total-cut > product_bound(n,p,q):
        print("WIN", (p,q,a,k,b), "size",total-cut,"product",product_bound(n,p,q),
              "retained capped (x,j,y) z=0,1",keep0,keep1,flush=True)
    return total-cut, min(left_cost,right_cost)-cut

grids = [(n,2,2,range(1,10)) for n in (65,66,67)]
grids += [(n,p,q,(1,2,3,5,7)) for n in (36,37)
          for p,q in ((2,5),(5,5),(3,9),(8,12))]
counts = Counter()
for n,p,q,ks in grids:
    best = product_bound(n,p,q)
    rows = []
    mixed = 0
    for k in ks:
        by_split = []
        # Complementation interchanges a and b when p=q.
        top = (n-1-k)//2 if p==q else n-1-k
        for a in range(top+1):
            size,improvement = solve(n,p,q,a,k)
            gap = size-best
            counts["win" if gap>0 else "tie" if gap==0 else "loss"] += 1
            mixed += improvement>0
            by_split.append((gap,a))
            if gap>0:
                raise SystemExit
        g = max(v for v,a in by_split)
        opt = [a for v,a in by_split if v==g]
        rows.append((k,g,opt))
    print("n,p,q", (n,p,q), "strict improvements over both one-sided cuts",mixed)
    if (p,q)==(2,2):
        print("(k, best gap over splits, maximizing a up to reflection)",rows)
    else:
        print("k with a tie", [k for k,g,_ in rows if g==0],
              "best gap for k>=2",max(g for k,g,_ in rows if k>=2))
print("totals",dict(counts))
```
