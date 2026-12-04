```python
import os, tempfile, time
from pathlib import Path
root = Path(tempfile.mkdtemp(prefix="prism_masks_"))
src = r'''
import itertools as it
import numpy as np
import networkx as nx

# Terminal IDs: forward top rim i, forward bottom rim 5+i, spoke 10+i.
# At each prism vertex, in top-then-bottom order, list the pairs
# (backward rim, spoke), (spoke, forward rim), (backward rim, forward rim).
E = []
for j,i in it.product(range(2),range(5)):
    a,b,s = 5*j+(i-1)%5,5*j+i,10+i
    E += [(a,s),(s,b),(a,b)]
G = nx.Graph(E)
assert len(G)==15 and len(G.edges)==30 and nx.check_planarity(G)[0]
eid = {tuple(sorted(e)):i for i,e in enumerate(E)}
cycles = []
def dfs(v,path):
    for w in G[v]:
        if w==path[0]:
            if len(path)>=3 and path[1]<v and G.subgraph(path).number_of_edges()==len(path):
                cycles.append([eid[tuple(sorted(e))] for e in zip(path,path[1:]+path[:1])])
        elif w>path[0] and w not in path and len(path)<7:
            dfs(w,path+[w])
for v in G: dfs(v,[v])
cycles.sort(key=len)
tri = np.array([t for t in it.product(range(1,5),repeat=3)
                if sum(t)<=9 and 2*max(t)<=sum(t)],dtype=np.int8)
def eligible(P):
    # A shortest violating odd cycle can be assumed chordless in the core:
    # splitting on a chord gives two odd walks, of total length < 9+9.
    # Each edge's private path pair already gives a 9-cycle.
    S = np.minimum(2*P,9-2*P)
    delta = abs(9-4*P)
    ok = np.ones(len(P),dtype=bool)
    for c in cycles:
        t = S[:,c].sum(axis=1)
        ok &= t+(1-t%2)*delta[:,c].min(axis=1)>=9
    return ok

m3 = [i for i in range(128) if i.bit_count()==3]
compat = [[sum(1<<j for j,y in enumerate(m3)
               if max(0,3-p)<=(x&y).bit_count()<=4-p) for x in m3]
          for p in range(1,5)]
FULL=(1<<35)-1
def coloring(p):
    adj=[[] for _ in range(15)]
    for (a,b),q in zip(E,p):
        t=compat[int(q)-1]
        adj[a].append((b,t)); adj[b].append((a,t))
    def solve(D,queue):
        while queue:
            u=queue.pop()
            d=D[u]
            if not d: return
            j=d.bit_length()-1
            if d!=1<<j: continue
            for v,t in adj[u]:
                n=D[v]&t[j]
                if not n: return
                if n!=D[v]:
                    D[v]=n
                    if n&(n-1)==0: queue.append(v)
        k=min((v for v in range(15) if D[v]&(D[v]-1)),
              key=lambda v:D[v].bit_count(),default=-1)
        if k<0: return [m3[x.bit_length()-1] for x in D]
        d=D[k]
        while d:
            h=d&-d;d-=h
            DD=D.copy();DD[k]=h
            z=solve(DD,[k])
            if z is not None: return z
    assert tuple(p[:3])==(4,4,1)
    D=[FULL]*15
    # Spoke and backward rim disjoint; the forward rim is a triple
    # in the four-element complement of the spoke (two symmetry orbits).
    D[10]=1<<m3.index(7)
    D[4]=1<<m3.index(56)
    D[0]=(1<<m3.index(56))|(1<<m3.index(88))
    z=solve(D,[10,4])
    if z is not None:
        assert all(max(0,3-int(q))<=(z[a]&z[b]).bit_count()<=4-int(q)
                   for (a,b),q in zip(E,p))
    return z

def expanded(p):
    H=nx.Graph()
    n=15
    for (u,v),q in zip(E,p):
        for d in (2*int(q),9-2*int(q)):
            nx.add_path(H,[u,*range(n,n+d-1),v])
            n+=d-1
    return H
def oddg(H):
    D=nx.Graph()
    for u,v in H.edges:
        D.add_edges_from([((u,0),(v,1)),((u,1),(v,0))])
    return min(nx.shortest_path_length(D,(u,0),(u,1)) for u in H)
def mask_matrix():
    X=((np.arange(32768)[:,None]>>np.arange(15))&1).astype(np.int8)
    return np.column_stack((X,*[X[:,u]*X[:,v] for u,v in E]))
'''
(root/'core.py').write_text(src)
import sys
sys.path.insert(0,str(root))
from core import *
print("work",root,"triangle profiles",len(tri),"chordless cycle counts",
      {i:sum(len(c)==i for c in cycles) for i in range(3,8)},flush=True)
start=time.monotonic()
eligible_batches=[]
# Three independently varied triangle profiles A,B,C. Top vertices in
# cyclic order carry fixed,A,B,B,A; the five bottom vertices all carry C.
for a in tri:
    rows=[[4,4,1,*a,*b,*b,*a,*(list(c)*5)] for b in tri for c in tri]
    P=np.asarray(rows,dtype=np.int8)
    eligible_batches.append(P[eligible(P)])
P=np.vstack(eligible_batches)
np.save(root/'family.npy',P)
fail=[]
checked=0
for i,p in enumerate(P):
    if time.monotonic()-start>175: break
    if coloring(p) is None: fail.append(i)
    checked+=1
np.save(root/'fail.npy',np.array(fail,dtype=int))
print("three-block: total",len(tri)**3,"eligible",len(P),"exact target checks",checked,
      "unscaled failures",len(fail),"first",fail[:8],flush=True)

# Explicit independent search in the coefficient box: strength of the
# K8-like uniform occupancy penalty, optimizing over ALL eligible rows.
F=mask_matrix()
J=F[:,:15].sum(axis=1)
I=F[:,15:].sum(axis=1)
best=None
for b,c in it.product(range(-3,4),[-2,-1,1,2]):
    B=int((b*J+c*I).max())
    L=45*b+np.minimum(c*np.maximum(0,3-P),c*(4-P)).sum(axis=1)
    h=int(L.argmax())
    val=int(L[h])-7*B
    if best is None or val>best[0]: best=val,h,b,c,B,int(L[h])
gap,h,b,c,B,L=best
p=P[h]
H=expanded(p)
print("best uniform nonzero pair penalty:", "p="+''.join(map(str,p)),
      "b,c,B,L,L-7B",b,c,B,L,gap,"expanded n,m,planar,oddg",
      len(H),len(H.edges),nx.check_planarity(H)[0],oddg(H),"coloring",coloring(p))
print("first unscaled failures",[''.join(map(str,P[i])) for i in fail[:8]],
      "elapsed",round(time.monotonic()-start,1))
```
