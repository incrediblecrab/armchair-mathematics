```python
from math import comb
from functools import cache
from itertools import product, combinations_with_replacement
from collections import Counter
import numpy as np
import networkx as nx

@cache
def L(m,h):
    return sum(comb(m,i) for i in range(min(m,h)+1))

def product_sizes(n,p,q):
    k,e = divmod(n-p-q,2)
    assert e == 1
    return {p+2*j: 2*L(p+2*j,j)*L(q+2*(k-j),k-j) for j in range(k+1)}

def levels(m,t,extras1,extras2):
    thresholds = [(m+s+t)//2 for s in (extras1,extras2)]
    lo = max(0,min(T-s for T,s in zip(thresholds,(extras1,extras2))))
    # Above hi, membership is constant; with any partner, the favored
    # minimum already meets t and the opposite minimum from this cell is 0.
    hi = min(m,max(*thresholds,m+t-lo))
    return [(v,comb(m,v) if v < hi else L(m,m-v)) for v in range(lo,hi+1)]

def splice(n,p,q,d,f,h,l,s,t,sizes):
    # Role cells in order: (++), (--), (+-), (-+), (free,s), (t,free).
    # d,f are the positive block sizes of P,Q; s,t are 1 for +, 0 for -.
    X = d-h-t
    Y = n-2-X-h-l
    assert f == X+l+s and min(X,Y,h,l) >= 0
    px,qx = (d+p)//2,(f+p)//2
    py,qy = (n-1-d+q)//2,(n-1-f+q)//2
    left,right,common = [],[],0
    for (x,wx),(y,wy),u,v,a,b in product(
            levels(X,p,h+t,l+s),levels(Y,q,l+1-t,h+1-s),
            range(h+1),range(l+1),range(2),range(2)):
        P = x+u+t*b >= px and y+l-v+(1-t)*(1-b) >= py
        Q = x+v+s*a >= qx and y+h-u+(1-s)*(1-a) >= qy
        if not (P or Q):
            continue
        w = wx*wy*comb(h,u)*comb(l,v)
        if P and Q:
            common += w
        else:
            (left if P else right).append(((x,y,u,v,a,b),w))
    assert common+sum(w for _,w in left)==sizes[d]
    assert common+sum(w for _,w in right)==sizes[f]
    if not left or not right:
        return max(sizes[d],sizes[f])
    R = np.asarray([z for z,w in right],dtype=np.int32)
    xx,yy,uu,vv,aa,bb = R.T
    E = np.empty((len(left),len(right)),dtype=bool)
    pos = lambda z: np.maximum(z,0)
    for i,((x,y,u,v,a,b),_) in enumerate(left):
        I = pos(x+xx-X)+pos(Y-y-yy)+pos(u+uu-h)+pos(v+vv-l)+a*aa+b*bb
        O = pos(X-x-xx)+pos(y+yy-Y)+pos(h-u-uu)+pos(l-v-vv)+(1-a)*(1-aa)+(1-b)*(1-bb)
        E[i] = (I<p)|(O<q)
    def twins(M,side):
        _,reps,ids = np.unique(np.packbits(M,axis=1),axis=0,
                                return_index=True,return_inverse=True)
        ids = ids.reshape(-1).tolist()
        W = [0]*len(reps)
        for k,(_,w) in zip(ids,side):
            W[k] += w
        return reps,ids,W
    lr,li,lw = twins(E,left)
    rr,ri,rw = twins(E.T,right)
    off = len(lw)
    G = nx.DiGraph()
    G.add_weighted_edges_from(((-1,i,w) for i,w in enumerate(lw)),weight='capacity')
    G.add_weighted_edges_from(((off+j,-2,w) for j,w in enumerate(rw)),weight='capacity')
    G.add_weighted_edges_from(((i,off+j,(1<<n)+1)
                               for i,j in np.argwhere(E[np.ix_(lr,rr)]).tolist()),weight='capacity')
    cut,(S,T) = nx.minimum_cut(G,-1,-2)
    keepL = [i for i,k in enumerate(li) if k in S]
    keepR = [j for j,k in enumerate(ri) if off+k in T]
    opt = common+sum(left[i][1] for i in keepL)+sum(right[j][1] for j in keepR)
    assert not E[np.ix_(keepL,keepR)].any()
    assert opt==sizes[d]+sizes[f]-common-cut and opt>=max(sizes[d],sizes[f])
    if opt>max(sizes.values()):
        print("WIN cells", (X,Y,h,l,1,1), "parameters",(n,p,q,d,f,h,l,s,t),
              "common,cut,opt,B",(common,cut,opt,max(sizes.values())),
              "levels", levels(X,p,h+t,l+s), levels(Y,q,l+1-t,h+1-s),
              "keep all common and these exclusive profiles",
              [left[i][0] for i in keepL],[right[j][0] for j in keepR],flush=True)
    return opt

for n,p,q,radius in [(67,8,8,8),(57,4,8,6),(57,3,9,6),(67,12,12,6)]:
    sizes = product_sizes(n,p,q)
    B = max(sizes.values())
    top_two_values = sorted(set(sizes.values()),reverse=True)[:2]
    dims = sorted(d for d,w in sizes.items() if w in top_two_values)
    tally = Counter()
    best_suboptimal = None
    witness = None
    for d,f in combinations_with_replacement(dims,2):
        for s,t in product(range(2),repeat=2):
            for h in range(radius+1):
                l = f-d+h+t-s
                X = d-h-t
                Y = n-2-X-h-l
                if l<0 or h+l>radius or min(X,Y)<0:
                    continue
                opt = splice(n,p,q,d,f,h,l,s,t,sizes)
                input_size = max(sizes[d],sizes[f])
                tally["pairs"] += 1
                tally["improved_larger_input"] += opt>input_size
                tally["equal_B"] += opt==B
                tally["above_B"] += opt>B
                if input_size<B and (best_suboptimal is None or opt>best_suboptimal):
                    best_suboptimal,witness = opt,(d,f,h,l,s,t)
                if opt>input_size:
                    print("positive trade", (n,p,q,d,f,h,l,s,t),opt-input_size,opt-B,flush=True)
    print("n,p,q", (n,p,q), "positive block sizes",dims, "max switched h+l",radius,
          "B",B,dict(tally),"best with both inputs suboptimal",best_suboptimal,
          "parameters d,f,h,l,s,t",witness,flush=True)
```
