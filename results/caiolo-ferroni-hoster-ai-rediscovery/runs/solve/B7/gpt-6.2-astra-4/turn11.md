```python
# Exact finite search in graphic and cographic matroids; use the graph atlas
# so the search set is specified independently of a random seed.
import networkx as nx
import numpy as np
from math import comb, factorial
from collections import Counter
import sympy as sp

def parts_ranks(g):
    n=len(g); edges=list(g.edges()); m=len(edges)
    # Component partitions after each edge subset. Encode them by color tuples.
    parts=[tuple(range(n))]
    for a,b in edges:
        lookup={}
        for p in set(parts):
            u,v=p[a],p[b]
            lookup[p]=tuple(u if x==v else x for x in p) if u!=v else p
        parts += [lookup[p] for p in parts]
    return np.array([n-len(set(p)) for p in parts],dtype=int)

def calc(ranks,m):
    r=int(ranks[-1]); N=1<<m
    ind=np.arange(N); flat=np.ones(N,dtype=bool)
    for j in range(m):
        a=ind[(ind&(1<<j))==0]
        flat[a]&=ranks[a]<ranks[a|(1<<j)]
    layers=[ind[flat & (ranks==i)] for i in range(r+1)]
    # Python integer arithmetic. For each rank-j flat A compute F*_A, then
    # the subset zeta transform sums these polynomials over all A <= B.
    acc=[np.zeros((len(L),i+1),dtype=object) for i,L in enumerate(layers)]
    assert len(layers[0])==len(layers[-1])==1
    acc[0][0,0]=1
    H=np.zeros(r,dtype=object)
    for j in range(r):
        Z=np.zeros((N,j+1),dtype=object);Z[layers[j]]=acc[j]
        for b in range(m):
            V=Z.reshape(-1,2,1<<b,j+1);V[:,1,:,:]+=V[:,0,:,:]
        for k in range(j+1,r+1):
            d=k-j;row=(-1)**(d-1)*Z[layers[k]]
            for l in range(d+1):acc[k][:,l:l+j+1]+=row
            if k==r:
                for l in range(d):H[l:l+j+1]+=row[0]
    assert list(H)==list(reversed(H))
    return list(H)
def ga(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(c*comb(d-2*i,j-i) for i,c in enumerate(g)))
    return g
def real(g):
    if min(g)<0:return False
    if len(g)<=2:return True
    if len(g)==3:return g[1]**2>=4*g[2]*g[0]
    if len(g)==4:
        d,c,b,a=g
        return (b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d)>=0
    f=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
    return all(p.count_roots(-sp.oo,0)==p.degree() for p,k in f.sqf_list()[1])

def run():
    # For dense graphs graphic flats are computed more efficiently using connected partitions.
    from functools import lru_cache
    @lru_cache(None)
    def partitions(n):
        if not n:return [()]
        out=[]
        for p in partitions(n-1):
            out.append(p+(1<<(n-1),))
            for i in range(len(p)):
                out.append(p[:i]+(p[i]|(1<<(n-1)),)+p[i+1:])
        return out
    def graphic(g):
        n=len(g);N=1<<n
        con=[u and nx.is_connected(g.subgraph([i for i in range(n) if u>>i&1])) for u in range(N)]
        Fs=sorted((p for p in partitions(n) if all(con[u] for u in p)),key=len,reverse=True)
        ans=[];h=None
        for p in Fs:
            k=n-len(p)
            if not k:ans.append((1,));continue
            f=[0]*(k+1)
            if len(p)==1:h=[0]*k
            for b,v in zip(Fs,ans):
                d=len(b)-len(p)
                if d<=0 or not all(any((u&t)==u for t in p) for u in b):continue
                sg=(-1)**(d-1)
                for i,c in enumerate(v):
                    w=c*sg
                    for j in range(d+1):f[i+j]+=w
                    if len(p)==1:
                        for j in range(d):h[i+j]+=w
            ans.append(f)
        return h
    count=Counter(); minsep={}
    for g in nx.graph_atlas_g():
        v=len(g);m=g.number_of_edges()
        if not v or not nx.is_connected(g):continue
        cases=[]
        if v>=6:cases.append(('graphic',graphic(g)))
        if m<=13 and m-v+1>=5:
            ranks=parts_ranks(g)
            size=np.fromiter((i.bit_count() for i in range(1<<m)),int)
            cases.append(('cographic',calc(size+np.flip(ranks)-ranks[-1],m)))
        for typ,h in cases:
            r=len(h);a=ga(h);count[typ,r]+=1
            if not real(a):
                print("FOUND",typ,list(g.edges()),h,a);return
    print("Exact root checks passed:",sorted(count.items()))
run()
```
