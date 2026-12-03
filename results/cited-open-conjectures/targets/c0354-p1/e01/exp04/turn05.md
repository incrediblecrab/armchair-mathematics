```python
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb, prod
import numpy as np
import networkx as nx

@cache
def T(t, r):
    # Sum_{j=0}^r C(t+2r,j), by two applications of Pascal's rule.
    if r == 0:
        return 1
    m = t + 2*r - 2
    return 4*T(t, r-1) + comb(m, r) - comb(m, r-1)

@cache
def bins(m, cap, safe):
    if cap < 0:
        return ()
    cap = min(cap, m)
    s = max(0, min(cap, safe))
    return ((0, s, sum(comb(m,j) for j in range(s+1))),) + tuple(
        (j,j,comb(m,j)) for j in range(s+1,cap+1))

def solve(p, q, h, r0, r1, B):
    n = p+q+2*h+1
    r = (r0,r1)
    m = (p+2*r0,p-1+2*r1)
    c = sorted({0,n-1,m[0],m[0]+1,m[1],m[1]+1})
    d = tuple(b-a for a,b in zip(c,c[1:]))
    sides = []
    for e in (0,1):
        wt, desc, low, high = [], [], [], []
        for mid in product(*(range(v+1) for v in d[1:-1])):
            left = r[e]-sum(d[j]-mid[j-1] for j in range(1,len(d)-1) if c[j+1]<=m[e])
            right = h-r[e]-sum(mid[j-1] for j in range(1,len(d)-1) if c[j]>m[e])
            wm = prod(comb(v,j) for v,j in zip(d[1:-1],mid))
            # In a merged prefix bin the prefix alone guarantees p common
            # ones and contributes no common zeros; dually for the suffix.
            for a,b,wa in bins(d[0],left,d[0]-p-r[1-e]):
                for u,v,wu in bins(d[-1],right,d[-1]-q-(h-r[1-e])):
                    wt.append(wa*wm*wu)
                    desc.append((a,b,mid,u,v))
                    low.append((d[0]-b,*mid,u))
                    high.append((d[0]-a,*mid,v))
        assert sum(wt)==2*T(p-e,r[e])*T(q-1+e,h-r[e])
        sides.append((wt,desc,np.array(low,dtype=np.int16),np.array(high,dtype=np.int16)))
    (wl,dl,x,X),(wr,dr,y,Y) = sides
    I = np.zeros((len(wl),len(wr)),dtype=np.int16)
    O = np.zeros_like(I)
    for j,k in enumerate(d):
        I += np.maximum(0,x[:,j,None]+y[:,j]-k)
        O += np.maximum(0,k-X[:,j,None]-Y[:,j])
    bad = (I<p)|(O<q)
    whole = max(sum(wl)+sum(w for w,k in zip(wr,~bad.any(0)) if k),
                sum(wr)+sum(w for w,k in zip(wl,~bad.any(1)) if k))

    def merge(A,weights):
        _, ix, inv = np.unique(np.packbits(A,axis=1),axis=0,
                               return_index=True,return_inverse=True)
        inv = inv.ravel()
        w = [0]*len(ix)
        for k,v in zip(inv,weights):
            w[int(k)] += v
        return ix,inv,w

    il,L,wl2 = merge(bad,wl)
    ir,R,wr2 = merge(bad.T,wr)
    a,b = len(wl2),len(wr2)
    s,t = a+b,a+b+1
    W = sum(wl2)+sum(wr2)
    G = nx.DiGraph()
    G.add_weighted_edges_from(((s,i,w) for i,w in enumerate(wl2)),weight="capacity")
    G.add_weighted_edges_from(((a+j,t,w) for j,w in enumerate(wr2)),weight="capacity")
    i,j = np.nonzero(bad[np.ix_(il,ir)])
    G.add_edges_from(zip(i.tolist(),(a+j).tolist()),capacity=W+1)
    cut,(src,snk) = nx.minimum_cut(G,s,t)
    kl = np.array([int(k) in src for k in L])
    kr = np.array([a+int(k) in snk for k in R])
    opt = sum(w for w,k in zip(wl,kl) if k)+sum(w for w,k in zip(wr,kr) if k)
    assert opt==W-cut and opt>=whole and not bad[np.ix_(kl,kr)].any()
    if opt>B:
        print("WIN n,p,q,r0,r1", (n,p,q,r0,r1), "cells",d,
              "admitted",W,"cut",cut,"optimum",opt,"product",B)
        for e,desc,mask in ((0,dl,kl),(1,dr,kr)):
            print("slice",e,"retained (prefix holes lo,hi; middle counts; suffix ones lo,hi)",
                  [v for v,k in zip(desc,mask) if k],flush=True)
    return opt,whole

# Stress asymmetric near-ties: select the two closest competing product
# radii by relative count, separately near r=0 and well inside the range.
for h in (24,47,83,127):
    candidates = {}
    for p in (2,3,4,6,9,12):
        for q in range(p+1,3*h+1):
            values = [2*T(p,i)*T(q,h-i) for i in range(h+1)]
            i,j = sorted(range(h+1),key=values.__getitem__,reverse=True)[:2]
            if abs(i-j)!=1:
                continue
            group = "edge" if min(i,j)<=1 else "interior" if min(i,j)>=h//8 else None
            if group:
                score = (Fraction(values[i]-values[j],values[i]),p+q,p,q)
                if group not in candidates or score<candidates[group][0]:
                    candidates[group]=(score,p,q,i,j,values[i],values[j])
    for group,(_,p,q,i,j,B,B2) in candidates.items():
        radii = range(max(0,min(i,j)-3),min(h,max(i,j)+3)+1)
        ties, joint, tested = [],0,0
        best_strict = None
        for r0,r1 in product(radii,repeat=2):
            if abs(r0-r1)>4:
                continue
            opt,whole = solve(p,q,h,r0,r1,B)
            tested += 1
            if opt>B:
                raise SystemExit
            joint += opt>whole
            if opt==B:
                ties.append((r0,r1))
            elif best_strict is None or opt>best_strict:
                best_strict=opt
        print(group, "n,p,q",(p+q+2*h+1,p,q),"top product radii",(i,j),
              "product count",B,"runner-up product deficit",B-B2,
              "exact cuts",tested,"ties",ties,
              "smallest strict glued deficit",None if best_strict is None else B-best_strict,
              "cuts beating both whole-slice choices",joint,flush=True)
```
