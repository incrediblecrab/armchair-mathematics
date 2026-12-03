```python
import itertools as I
from collections import Counter
from functools import lru_cache
from time import monotonic
import networkx as nx
import numpy as np
from pysat.solvers import Solver

# Seek an inductive sufficient relation, not just another layer of successful closures.
# Generic type b has exactly b bare children, placed first in its canonical order.
start=monotonic()
O=tuple(I.permutations(range(3)))
pairs=((0,1),(0,2),(1,2))
R=(1,1,2,3)
def enc(k,c,d): return 12*k+4*c+d
def K(t): return t//12
def C(t): return t//4%3
def D(t): return t%4
L=tuple(enc(k,c,d) for k in range(4)
        for c in ((0,) if k==2 else (1,2))
        for d in ((0,) if k==3 else (1,2,3)))
li={t:i for i,t in enumerate(L)}
N=len(L)
def dominates(t,u): return K(t)==K(u) and C(t)>=C(u) and D(t)>=D(u)
def maximal(W):
    blocks={}
    for s in W: blocks.setdefault(tuple(map(K,s)),[]).append(s)
    return frozenset(s for block in blocks.values() for s in block if not any(
        w!=s and all(dominates(t,u) for t,u in zip(w,s)) for w in block))
def num(a): return (li[a[0]]*N+li[a[1]])*N+li[a[2]]
def pack(a): return (a[0]*48+a[1])*48+a[2]
def unpack(z): return (z//2304,z//48%48,z%48)
@lru_cache(None)
def downcode(z):
    s=unpack(z)
    return sum(1<<num(u) for u in I.product(*[[u for u in L if dominates(t,u)] for t in s]))
def readmask(m):
    return {s for s in I.product(L,repeat=3) if (m>>num(s))&1}
def maskof(S): return sum(1<<num(s) for s in S)
def exact(g,p):
    ds=dict(nx.all_pairs_shortest_path_length(g))
    b=tuple(v for v in g if min(ds[x][v] for x in p)<=2)
    cnf=[]
    for v in g:
        q=[4*v+c+1 for c in range(4)]
        cnf.append(q)
        cnf.extend([-a,-t] for a,t in I.combinations(q,2))
        for w in g:
            if w>v:
                cnf.extend([-q[c],-(4*w+c+1)] for c,r in enumerate(R) if ds[v][w]<=r)
    W=set()
    with Solver(name='g4',bootstrap_with=cnf) as s:
        while s.solve():
            m=set(s.get_model())
            a={v:next(c for c in range(4) if 4*v+c+1 in m) for v in b}
            s.add_clause([-(4*v+c+1) for v,c in a.items()])
            W.add(tuple(enc(a[x],min([2]+[ds[x][v] for v in b if a[v]==2]),
                                 min([3]+[ds[x][v] for v in b if a[v]==3])) for x in p))
    return W,tuple(tuple(min(2,ds[x][y]) for y in p) for x in p)

p=nx.petersen_graph()
q=tuple(sorted(p[0])); p.remove_node(0)
seeds=[('V',nx.empty_graph(1),(0,0,0)),('P',p,q)]
for i,g in enumerate(nx.graph_atlas_g()):
    q=tuple(v for v in g if g.degree(v)==2)
    if len(q)==3 and all(d in (2,3) for _,d in g.degree()) and nx.is_connected(g) and g.subgraph(q).number_of_edges():
        seeds.append((str(i),g,q))

Wlist=[]; Glist=[]
@lru_cache(None)
def register(W,G):
    j=len(Wlist)
    Wlist.append(np.array(W,dtype=np.int16).reshape((-1,3)))
    Glist.append(G)
    return j
def variants(W,G):
    return tuple(sorted({register(tuple(sorted(tuple(a[i] for i in o) for a in W)),
                                  tuple(tuple(G[i][j] for j in o) for i in o)) for o in O}))
seedtypes=[]
for name,g,p in seeds:
    W,G=exact(g,p)
    seedtypes.append(variants(maximal(W),G))
    if name=='P': cap=W

@lru_cache(None)
def ok(i,j,mid):
    a=Wlist[i][:,1,None]; b=Wlist[j][None,:,0]
    x=Wlist[i][:,0,None]; y=Wlist[j][None,:,1]
    return ((K(a)!=K(b))&(C(a)+C(b)>=2)&(D(a)+D(b)>=3)&
            (C(x)+C(y)+mid>=1)&(D(x)+D(y)+mid>=2))

@lru_cache(None)
def compose_mask(i0,i1,i2):
    ids=(i0,i1,i2)
    gg=[Glist[i] for i in ids]
    mid=[g[0][1] for g in gg]
    valid=(ok(i0,i1,mid[2])[:,:,None]&ok(i1,i2,mid[0])[None,:,:]&
           ok(i2,i0,mid[1]).T[:,None,:])
    for i in range(3):
        if mid[i]>0 and mid[(i+1)%3]==mid[(i+2)%3]==0:
            w=Wlist[ids[i]]
            sh=[1,1,1]; sh[i]=-1
            valid &= ((K(w[:,0])!=3)|(K(w[:,1])!=3)).reshape(sh)
    ix=np.nonzero(valid)
    tt=[Wlist[x][j] for x,j in zip(ids,ix)]
    code=np.zeros(len(ix[0]),dtype=np.int32)
    for i in range(3):
        h=(i-1)%3; j=(i+1)%3
        e=tt[i][:,2]; l=tt[h][:,1]; r=tt[j][:,0]
        dl=1+gg[i][2][0]; dr=1+gg[i][2][1]
        cc=np.minimum(C(e),np.minimum(dl+C(l),dr+C(r)))
        dd=np.minimum(D(e),np.minimum(dl+D(l),dr+D(r)))
        if dl==1 and mid[h]==0: dd=np.minimum(dd,2+D(tt[j][:,1]))
        if dr==1 and mid[j]==0: dd=np.minimum(dd,2+D(tt[h][:,0]))
        code=48*code+12*K(e)+4*cc+dd
    mask=0
    for z in np.unique(code).tolist(): mask|=downcode(z)
    return mask

def caphits(W):
    # Petersen ports have mutual distance 3, and no cap state has two D ports.
    assert all(sum(K(t)==3 for t in b)<=1 for b in cap)
    return sum(any(all(K(t)!=K(u) and C(t)+C(u)>=2 and D(t)+D(u)>=3 for t,u in zip(a,b))
                   for a in W) for b in cap)
def geomb(b):
    return tuple(tuple(0 if i==j else 1 if max(i,j)<b else 2 for j in range(3)) for i in range(3))

full=(1<<(N**3))-1
old=[full]*4
types=seedtypes[:]
for rnd in range(1,9):
    M=old[:]; cnt=Counter()
    for xyz in I.combinations_with_replacement(range(len(types)),3):
        b=xyz.count(0)
        if not M[b]: continue
        for ids in I.product(*(types[i] for i in xyz)):
            M[b]&=compose_mask(*ids); cnt[b]+=1
            if not M[b]: break
    generic=[]
    for b in range(4):
        S=readmask(M[b])
        orders=[o for o in O if all((i<b)==(o[i]<b) for i in range(3))]
        S=set.intersection(*({tuple(a[i] for i in o) for a in S} for o in orders))
        M[b]=maskof(S); W=maximal(S); generic.append(variants(W,geomb(b)))
        print("round",rnd,"bare_children",b,"tested",cnt[b],"common",len(S),"maximal",len(W),
              "cap_hits",caphits(W),"low_words",sorted({''.join('AB'[K(t)] for t in a) for a in W if all(K(t)<2 for t in a)}),
              "example",min(W,default=None),flush=True)
    print("seconds",round(monotonic()-start,2),"distinct_compositions",compose_mask.cache_info().currsize,flush=True)
    if M==old:
        print("FIXED POINT: all recursive depths certified" if all(caphits(readmask(m)) for m in M)
              else "fixed point too weak; split abstract types")
        break
    if not all(M) or not all(caphits(readmask(m)) for m in M):
        print("intersection abstraction too weak; not an uncolourable graph")
        break
    old=M
    types=seedtypes+[a for j,a in enumerate(generic) if a not in seedtypes and a not in generic[:j]]
    if monotonic()-start>190: break
```
