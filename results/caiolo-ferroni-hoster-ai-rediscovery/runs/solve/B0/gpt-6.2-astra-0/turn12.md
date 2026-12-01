```python
from math import comb
from collections import Counter
import networkx as nx

def partitions(n):
    parts=[()]
    for i in range(n):
        bit=1<<i
        parts=[u+(bit,) for u in parts]+[u[:j]+(u[j]|bit,)+u[j+1:] for u in parts for j in range(len(u))]
    return sorted(parts,key=len,reverse=True)

def setup(n):
    pp=partitions(n)
    edges=[(i,j) for i in range(n) for j in range(i)]
    masks=[]
    for p in pp:
        masks.append(sum(1<<k for k,(i,j) in enumerate(edges) if any((v>>i)&(v>>j)&1 for v in p)))
    lowers=[[j for j in range(i) if masks[j]&~m==0] for i,m in enumerate(masks)]
    return pp,lowers

def graphic(G,pp,lowers):
    n=len(G)
    nb=[sum(1<<j for j in G[i]) for i in range(n)]
    connected=[False]*(1<<n)
    for m in range(1,1<<n):
        seen=front=m&-m
        while front:
            b=front&-front
            x=nb[b.bit_length()-1]&m&~seen
            front=(front^b)|x;seen|=x
        connected[m]=seen==m
    valid=[all(connected[b] for b in p) for p in pp]
    top=max(j for j,v in enumerate(valid) if v)
    F={0:[1]}
    if top==0:return (1,)
    for i in range(1,top+1):
        if not valid[i]:continue
        r=n-len(pp[i])
        sums=[[0]*(k+1) for k in range(r)]
        for j in lowers[i]:
            if valid[j]:
                f=F[j];a=sums[len(f)-1]
                for l,v in enumerate(f):a[l]+=v
        f=[0]*(r+1)
        for k,a in enumerate(sums):
            d=r-k;sg=(-1)**d
            for l,v in enumerate(a):
                for b in range(d+1):f[l+b]-=sg*v
        F[i]=f
        if i==top:
            for k,a in enumerate(sums):
                d=r-k;sg=(-1)**d
                for l,v in enumerate(a):f[l+d]+=sg*v
            assert not f[-1] and f[:-1]==f[-2::-1]
            return tuple(f[:-1])
def gamma(h):
    a=list(h); d=len(h)-1; g=[]
    for i in range(d//2+1):
        g.append(a[i])
        for j in range(d-2*i+1):a[i+j]-=g[-1]*comb(d-2*i,j)
    assert not any(a)
    return g

cnt=Counter();mins={}; cfg={};bad=[]
for G in nx.graph_atlas_g():
    n=len(G)
    if n not in cfg:cfg[n]=setup(n)
    h=graphic(G,*cfg[n]);g=gamma(h);r=n-nx.number_connected_components(G)
    cnt[r]+=1
    assert min(g)>0
    if len(g)==3:
        disc=g[1]**2-4*g[0]*g[2]
        if disc<0:bad.append((nx.to_graph6_bytes(G,header=False),h,g,disc))
        if r not in mins or disc<mins[r][0]:mins[r]=(disc,tuple(g),h,nx.to_graph6_bytes(G,header=False).strip())
print("rank counts",sorted(cnt.items()),"minimum discriminants",mins,"counterexamples",bad[:3])
```
