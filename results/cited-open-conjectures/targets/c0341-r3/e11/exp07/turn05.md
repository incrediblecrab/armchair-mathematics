```python
import itertools as it
import time
from collections import Counter
import numpy as np

start=time.monotonic()
E=[]
for j,i in it.product(range(2),range(5)):
    a,b,s=5*j+(i-1)%5,5*j+i,10+i
    E.extend(((a,s),(s,b),(a,b)))
I=np.arange(32768)
X=((I[:,None]>>np.arange(15))&1).astype(np.int16)
V=np.column_stack([X[:,5*j:5*j+5].sum(1) for j in range(3)]).astype(np.int16)
Y=np.column_stack([sum(X[:,u]*X[:,v] for u,v in E[15*j+t:15*j+15:3])
                   for j in range(2) for t in range(3)]).astype(np.int16)
F=np.unique(np.column_stack((V,Y)),axis=0)
V,Y=F[:,:3].copy(),F[:,3:].copy()
first=np.r_[0,1+np.flatnonzero(np.any(V[:-1]!=V[1:],axis=1))]
V=V[first]
bs=np.array(list(it.product(range(-3,4),repeat=3)),dtype=np.int16)
cs=np.array(list(it.product(range(-2,3),repeat=3)),dtype=np.int16)
BV=bs@V.T

# Optimize pair contribution over EVERY triangle- and rim-eligible
# assignment, *without* requiring the labels to have coefficient symmetry.
def good(t):
    return sum(t)<=9 and 2*max(t)<=sum(t)
tri=[t for t in it.product(range(1,5),repeat=3) if good(t)]
pent=[]
for t in it.product(range(1,5),repeat=5):
    s=sum(min(2*p,9-2*p) for p in t)
    if s+(1-s%2)*min(abs(9-4*p) for p in t)>=9: pent.append(t)
pent=np.asarray(pent)
def f(c,p):
    return sum(min(z*max(0,3-d),z*(4-d)) for z,d in zip(c,p))
def side(c,top):
    best=[max((f(c,t),t) for t in tri if t[2]==d) for d in range(1,5)]
    pp=pent[pent[:,0]==1] if top else pent
    val=np.array([v for v,t in best])[pp-1]
    if top: val[:,0]=f(c,(4,4,1))
    h=int(val.sum(1).argmax()); rim=pp[h]
    return int(val[h].sum()),tuple(z for i,d in enumerate(rim)
          for z in ((4,4,1) if top and i==0 else best[d-1][1]))
sides=[[side(tuple(map(int,c)),top) for c in cs] for top in (True,False)]
CC=np.array([(*c,*d) for c in cs for d in cs],dtype=np.int16)
pairL=np.array([s[0]+t[0] for s in sides[0] for t in sides[1]],dtype=np.int16)
print("distinct mask signatures",len(F),"occupancy triples",len(V),
      "rim profiles",len(pent),"coefficient vectors",len(bs)*len(CC),flush=True)

import networkx as nx
G=nx.Graph(E)
eid={tuple(sorted(e)):i for i,e in enumerate(E)}
cycles=[]
def dfs(v,path):
    for w in G[v]:
        if w==path[0] and len(path)>=3 and path[1]<v:
            if G.subgraph(path).number_of_edges()==len(path):
                cycles.append([eid[tuple(sorted(e))] for e in zip(path,path[1:]+path[:1])])
        elif w>path[0] and w not in path and len(path)<7: dfs(w,path+[w])
for v in G: dfs(v,[v])
def og(p):
    def dist(c):
        s=sum(min(2*p[i],9-2*p[i]) for i in c)
        return s+(1-s%2)*min(abs(9-4*p[i]) for i in c)
    return min([9]+[dist(c) for c in cycles])

gHist=Counter(); hit=[];best=-1000;examples=[]
tight_nonzero=0
for lo in range(0,len(CC),48):
    c=CC[lo:lo+48]
    # First maximize the six pair terms within each occupancy triple.
    CY=np.maximum.reduceat(Y@c.T,first,axis=0)
    B=(BV[:,:,None]+CY[None,:,:]).max(axis=1)
    lhs=15*bs.sum(1)[:,None]+pairL[None,lo:lo+len(c)]
    gap=lhs-7*B
    z,n=np.unique(gap,return_counts=True)
    gHist.update(dict(zip(map(int,z),map(int,n))))
    for bi,j in zip(*np.where(gap>0)):
        hit.append((int(bi),lo+int(j),int(B[bi,j]),int(lhs[bi,j])))
    # Nontrivial mixed pair terms only, for a reproducible near miss.
    mixed=(c.min(1)<0)&(c.max(1)>0)
    if mixed.any():
        h=int(gap[:,mixed].max())
        if h>=best:
            if h>best:examples.clear();best=h
            for bi,j in zip(*np.where((gap==h)&mixed)):
                if len(examples)>=16:break
                k=lo+int(j);u,v=divmod(k,125)
                p=sides[0][u][1]+sides[1][v][1]
                if og(p)==9:
                    examples.append((tuple(map(int,bs[bi])),tuple(map(int,c[j])),
                        ''.join(map(str,p)),int(B[bi,j]),int(lhs[bi,j])))
print("triangle+rim relaxation gap upper bounds (nonnegative bins)",
      sorted((k,v) for k,v in gHist.items() if k>=0),
      "positives",len(hit),"distinct positive c",len({k for i,k,B,L in hit}),flush=True)
print("mixed-sign best relaxed gap",best,"verified maximizers",examples[:3])

# Exact refinement, if needed: all five top triangles and all five bottom
# triangles must also satisfy the five rectangular face inequalities.
# Enumerate only near-optimal assignments; if budget exhausted, report
# survivors instead of treating them as exclusions.
from functools import lru_cache
def shortok(q):
    z=sum(min(2*x,9-2*x) for x in q)
    return z+(1-z%2)*min(abs(9-4*x) for x in q)>=9
byc={}
for i,k,B,L in hit:
    byc[k]=min(byc.get(k,1000),int(7*B-15*bs[i].sum()+1))
pruned=tested=unresolved=0
for k,lim in sorted(byc.items(),key=lambda z:-z[1]):
    if time.monotonic()-start>235:
        unresolved+=1;continue
    u,v=divmod(k,125)
    p=sides[0][u][1]+sides[1][v][1]
    if og(p)==9:
        i,_,B,L=next(h for h in hit if h[1]==k and h[3]>7*h[2])
        print("STRICT",p,bs[i],CC[k],B,L,flush=True)
        break
    # Relaxation to two adjacent prism columns: five-cycle max-plus DP
    # over ordered incoming pair (top backward-spoke,bottom backward-spoke).
    top,bottom=map(lambda x:tuple(map(int,x)),(cs[u],cs[v]))
    states=list(it.product(range(1,5),repeat=2))
    arr=np.full((2,16,16),-1000,dtype=np.int16)
    for fixed in range(2):
        for a,b in it.product([(4,4,1)] if fixed else tri,tri):
            val=f(top,a)+f(bottom,b)
            i=states.index((a[0],b[0]))
            for j,(x,y) in enumerate(states):
                if shortok((a[1],x,y,b[1])):
                    arr[fixed,i,j]=max(arr[fixed,i,j],val)
    d=arr[1]
    for _ in range(4):d=(d[:,:,None]+arr[0,None,:,:]).max(1)
    upper=int(d.diagonal().max())
    if upper<lim:pruned+=1
    else:
        tested+=1
        if tested<=4:print("remaining coefficient sextuple",top,bottom,
                            "necessary pair contribution",lim,"face upper",upper)
else:
    print("extra rectangular-face pruned sextuples",pruned,
          "still positive in separate relaxations",tested,"not refined",unresolved)
print("elapsed",round(time.monotonic()-start,1))
```
