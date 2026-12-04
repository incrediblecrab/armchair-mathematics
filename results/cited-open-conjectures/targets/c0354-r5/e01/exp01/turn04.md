```python
from math import comb
from functools import cache
from itertools import product
from collections import Counter
import networkx as nx
import numpy as np

@cache
def L(m,h):
    if h < 0:
        return 0
    if h >= m:
        return 1 << m
    term = total = 1
    for i in range(1,h+1):
        term = term*(m-i+1)//i
        total += term
    return total

def size(p,q,k,j):
    return 2*L(p+2*j,j)*L(q+2*(k-j),k-j)

def bounds(D,h,l,s,t):
    il = min(-h-t,D-l-s)
    jl = min(-l-1+t,-D-h-1+s)
    return il,max(0,D,-h-t-il),jl,max(0,-D,-l-1+t-jl)

@cache
def template(D,h,l,s,t,p0,q0):
    il,ih,jl,jh = bounds(D,h,l,s,t)
    common,left,right = [],[],[]
    for z in product(range(il,ih+1),range(jl,jh+1),
                     range(h+1),range(l+1),range(2),range(2)):
        i,j,u,v,a,b = z
        P = i+u+t*b >= 0 and j+l-v+(1-t)*(1-b) >= 0
        Q = i+v+s*a >= D and j+h-u+(1-s)*(1-a) >= -D
        if P or Q:
            (common if P and Q else left if P else right).append(z)
    i,j,u,v,a,b = np.array(left,dtype=int).T[:,:,None]
    ii,jj,uu,vv,aa,bb = np.array(right,dtype=int).T
    dx = p0+h+t+i+ii
    dy = q0+l+1-t+j+jj
    pos = lambda x: np.maximum(x,0)
    I = pos(dx)+pos(-dy)+pos(u+uu-h)+pos(v+vv-l)+a*aa+b*bb
    O = pos(-dx)+pos(dy)+pos(h-u-uu)+pos(l-v-vv)+(1-a)*(1-aa)+(1-b)*(1-bb)
    E = (I<p0)|(O<q0)
    def twins(M):
        _,reps,ids = np.unique(np.packbits(M,axis=1),axis=0,
                                return_index=True,return_inverse=True)
        return reps,ids.reshape(-1).tolist()
    lr,li = twins(E)
    rr,ri = twins(E.T)
    edges = np.argwhere(E[np.ix_(lr,rr)]).tolist()
    return common,left,right,li,ri,len(lr),len(rr),edges

def solve(n,p,q,d,f,h,l,s,t,B,sp,sq):
    D = (f-d)//2
    X,Y = d-h-t,n-1-d-(l+1-t)
    il,ih,jl,jh = bounds(D,h,l,s,t)
    # Once dx (resp. dy) is always nonnegative, further increases
    # of p (resp. q) cancel exactly in the comparison I<p (resp. O<q).
    p0 = min(p,max(1,-h-t-2*il))
    q0 = min(q,max(1,-l-1+t-2*jl))
    common,left,right,li,ri,nl,nr,edges = template(D,h,l,s,t,p0,q0)
    px,py = (d+p)//2,(n-1-d+q)//2
    def weights(m,T,lo,hi):
        return {i:(L(m,m-T-i) if i==hi else
                   comb(m,T+i) if 0<=T+i<=m else 0) for i in range(lo,hi+1)}
    wx,wy = weights(X,px,il,ih),weights(Y,py,jl,jh)
    def w(z):
        i,j,u,v,a,b=z
        return wx[i]*wy[j]*comb(h,u)*comb(l,v)
    c = sum(map(w,common))
    lw,rw = [0]*nl,[0]*nr
    for z,g in zip(left,li):
        lw[g] += w(z)
    for z,g in zip(right,ri):
        rw[g] += w(z)
    assert c+sum(lw)==sp and c+sum(rw)==sq
    G=nx.DiGraph()
    G.add_nodes_from((-1,-2))
    G.add_weighted_edges_from(((-1,i,v) for i,v in enumerate(lw) if v),weight='capacity')
    G.add_weighted_edges_from(((nl+i,-2,v) for i,v in enumerate(rw) if v),weight='capacity')
    G.add_weighted_edges_from(((i,nl+j,(1<<n)+1) for i,j in edges if lw[i] and rw[j]),
                              weight='capacity')
    cut,(S,T) = nx.minimum_cut(G,-1,-2)
    opt = sp+sq-c-cut
    assert opt>=max(sp,sq)
    if opt>B:
        keep = common+[z for z,g in zip(left,li) if g in S]+[z for z,g in zip(right,ri) if nl+g in T]
        keep = [z for z in keep if w(z)]
        assert sum(map(w,keep))==opt
        for i,j,u,v,a,b in keep:
            for ii,jj,uu,vv,aa,bb in keep:
                dx = 2*px+i+ii-X
                dy = 2*py+j+jj-Y
                I = max(dx,0)+max(-dy,0)+max(0,u+uu-h)+max(0,v+vv-l)+a*aa+b*bb
                O = max(-dx,0)+max(dy,0)+max(0,h-u-uu)+max(0,l-v-vv)+(1-a)*(1-aa)+(1-b)*(1-bb)
                assert I>=p and O>=q
        print("WIN n,p,q,d,f,h,l,s,t", (n,p,q,d,f,h,l,s,t),
              "cells", (X,Y,h,l,1,1),"px,py,ih,jh",(px,py,ih,jh),
              "common,cut,opt,B",(c,cut,opt,B),
              "retained (X ones-px,Y omissions-py,u,v,a,b); top i,j capped",keep,flush=True)
        raise SystemExit
    return opt

tot = Counter()
print("Testing both sides of adjacent product-size crossovers as q varies.",flush=True)
for p in (2,3,4,8):
    tally = Counter()
    best_trade = None
    tested = set()
    for k,j in product((8,20,50,100),range(4)):
        def ahead(q):
            return size(p,q,k,j)>=size(p,q,k,j+1)
        if ahead(p):
            continue
        lo,hi = p,2*p
        while not ahead(hi):
            lo,hi=hi,2*hi
        while hi-lo>1:
            mid=(hi+lo)//2
            if ahead(mid):
                hi=mid
            else:
                lo=mid
        assert not ahead(lo) and ahead(hi)
        for q in range(max(p,lo-1),hi+2):
            n=p+q+2*k+1
            d0=p+2*j
            B=max(size(p,q,k,jj) for jj in range(k+1))
            for d,f in ((d0,d0),(d0,d0+2),(d0+2,d0+2)):
                sp,sq = size(p,q,k,(d-p)//2),size(p,q,k,(f-p)//2)
                for s,t,h in product(range(2),range(2),range(4)):
                    l=f-d+h+t-s
                    key=(n,q,d,f,h,l,s,t)
                    if key in tested or min(l,d-h-t,n-2-d+t-l)<0 or h+l>3:
                        continue
                    tested.add(key)
                    opt = solve(n,p,q,d,f,h,l,s,t,B,sp,sq)
                    base=max(sp,sq)
                    tally['geometries']+=1
                    tally['input_at_B']+=base==B
                    tally['splice_at_B']+=opt==B
                    tally['positive_trade']+=opt>base
                    if opt>base and (best_trade is None or opt*best_trade[1]>best_trade[0]*B):
                        best_trade=(opt,B,base,key)
    print("p",p,dict(tally),"highest opt/B among positive trades (opt,B,base,key)",best_trade,flush=True)
    tot.update(tally)
print("total",dict(tot),flush=True)
```
