```python
from functools import cache
from itertools import product
from math import comb, prod
import numpy as np
import networkx as nx

@cache
def tail(m, r):
    return sum(comb(m, i) for i in range(r + 1))

def bins(m, maximum, safe):
    if maximum < 0:
        return []
    k = max(0, min(maximum, safe))
    return [(0, k, tail(m, k))] + [(j, j, comb(m, j)) for j in range(k+1, maximum+1)]

def exact(n, p, q, r0, r1):
    h = (n-p-q-1)//2
    rs = (r0, r1)
    m = (p+2*r0, p-1+2*r1)
    cut = sorted({0, m[0], m[0]+1, m[1], m[1]+1, n-1})
    d = tuple(b-a for a,b in zip(cut,cut[1:]))
    P, S = d[0], d[-1]
    sides = []
    for e, r in enumerate(rs):
        desc, x, w = [], [], []
        for mid in product(*(range(v+1) for v in d[1:-1])):
            ap = r - sum(d[j]-mid[j-1] for j in range(1,len(d)-1) if cut[j+1]<=m[e])
            cp = h-r - sum(mid[j-1] for j in range(1,len(d)-1) if cut[j]>m[e])
            wm = prod(comb(v,b) for v,b in zip(d[1:-1],mid))
            # If a <= P-p-r_other, then for every opposite set the
            # common prefix supplies >=p intersections and no omissions.
            # Thus all such prefix hole counts have identical conflicts.
            # The dual statement groups small common-suffix one counts.
            for lo,hi,wa in bins(P,min(P,ap),P-p-rs[1-e]):
                for lc,hc,wc in bins(S,min(S,cp),S-q-(h-rs[1-e])):
                    desc.append((lo,hi,mid,lc,hc))
                    x.append((P-lo,*mid,lc))
                    w.append(wm*wa*wc)
        assert sum(w)==2*tail(m[e],r)*tail(n-2-m[e],h-r)
        sides.append((desc,np.array(x,dtype=np.int32),w))
    (_,x,wx),(_,y,wy) = sides
    I = np.zeros((len(x),len(y)),dtype=np.int32)
    O = np.zeros_like(I)
    for j,v in enumerate(d):
        z = x[:,j,None]+y[:,j]-v
        I += np.maximum(z,0)
        O += np.maximum(-z,0)
    bad = (I<p)|(O<q)
    def twins(rows, weights):
        _, at, inv = np.unique(np.packbits(rows,axis=1),axis=0,
                               return_index=True,return_inverse=True)
        inv = inv.ravel()
        sums = [0]*len(at)
        for k,w in zip(inv,weights):
            sums[int(k)] += w
        return at,inv,sums
    il,l,wl = twins(bad,wx)
    ir,r,wr = twins(bad.T,wy)
    a,b = len(wl),len(wr)
    s,t = a+b,a+b+1
    W = sum(wl)+sum(wr)
    G = nx.DiGraph()
    G.add_weighted_edges_from(((s,i,w) for i,w in enumerate(wl)),weight="capacity")
    G.add_weighted_edges_from(((a+j,t,w) for j,w in enumerate(wr)),weight="capacity")
    i,j = np.nonzero(bad[np.ix_(il,ir)])
    G.add_edges_from(zip(i.tolist(),(a+j).tolist()),capacity=W+1)
    cost,(src,snk) = nx.minimum_cut(G,s,t)
    L = np.array([int(k) in src for k in l])
    R = np.array([a+int(k) in snk for k in r])
    kept = sum(w for w,k in zip(wx,L) if k)+sum(w for w,k in zip(wy,R) if k)
    assert kept==W-cost and not bad[np.ix_(L,R)].any()
    return kept,cost,d,sides,(L,R)

def sweep(p,q,h,D):
    n = p+q+2*h+1
    Blist = [2*tail(p+2*i,i)*tail(q+2*(h-i),h-i) for i in range(h+1)]
    B = max(Blist)
    best = [i for i,v in enumerate(Blist) if v==B]
    ties, tested = [],0
    for r0 in range(h+1):
        for r1 in range(max(0,r0-D),min(h,r0+D)+1):
            if p==q and r0+r1>h:
                continue
            orbit = {(r0,r1)}
            if p==q:
                orbit.add((h-r1,h-r0))
            tested += len(orbit)
            W = (2*tail(p+2*r0,r0)*tail(q-1+2*(h-r0),h-r0)
                 +2*tail(p-1+2*r1,r1)*tail(q+2*(h-r1),h-r1))
            if W<B:
                continue
            opt,cost,d,sides,keep = exact(n,p,q,r0,r1)
            if opt>B:
                print("WIN", (n,p,q,r0,r1), "cells",d,"count",opt,"cut",cost,
                      "product",B,"product r",best)
                for e,mask in enumerate(keep):
                    print("slice",e,"(prefix holes lo,hi; middle counts; suffix ones lo,hi)",
                          [v for v,k in zip(sides[e][0],mask) if k])
                return True
            if opt==B:
                ties.extend(orbit)
    assert tested==(h+1)*(2*D+1)-D*(D+1)
    print("n,p,q", (n,p,q), "ordered pairs with |r0-r1| <=",D,":",tested,
          "B_count",B,"product r",best,"ties",sorted(ties),flush=True)
    return False

# Include odd h with two competing product maximizers, and much larger
# dimensions where full cell-level conflict graphs would be expensive.
for params in [(2,2,27,3),(4,4,27,3),(4,4,63,2),(12,12,63,2),
               (2,2,127,2),(4,20,63,2),(3,15,127,2)]:
    if sweep(*params):
        break
```
