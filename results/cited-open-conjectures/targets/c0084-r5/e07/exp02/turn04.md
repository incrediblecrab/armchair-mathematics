```python
import time
from collections import Counter
from functools import lru_cache
import numpy as np

start = time.monotonic()
A = 2*np.eye(8, dtype=np.int16)
for a,b in [(1,3),(3,4),(2,4),(4,5),(5,6),(6,7),(7,8)]:
    A[a-1,b-1] = A[b-1,a-1] = -1
E = np.eye(8,dtype=np.int16)
roots = list(map(tuple,E)); seen=set(roots)
for b in roots:
    for i,c in enumerate(A@b):
        z=list(b); z[i]-=c; z=tuple(z)
        if z not in seen: seen.add(z); roots.append(z)
B=np.array(sorted((b for b in roots if min(b)>=0),key=lambda b:(sum(b),b)),dtype=np.int16)
R=np.vstack((B,-B)); rid={tuple(b):i for i,b in enumerate(R)}
P=np.array([[rid[tuple(z)] for z in R-(R@A@b)[:,None]*b] for b in B],dtype=np.uint8)
sr=np.array([rid[tuple(e)] for e in E]); S=P[sr]; I=np.arange(240,dtype=np.uint8)
bits=1<<np.arange(8)
assert P.shape==(120,240)
Dtail="876543245678765432456765432456543245432432"
Ktail="765432456765432456543245432432"
seed="34562453413245676543245613452431"
def perm(word):
    g=I
    for s in word: g=g[S[int(s)-1]]
    return g
def length(g): return (g[...,:120]>=120).sum(-1)
def dr(g): return (g[...,sr]>=120)@bits
def reduced(g):
    seq=[]
    while np.any(g[sr]>=120):
        j=int(np.flatnonzero(g[sr]>=120)[0]); seq.append(str(j+1)); g=g[S[j]]
    return ''.join(reversed(seq))
def subword(gs,word):
    h=np.argsort(gs,axis=1).astype(np.uint8)
    for s in word:
        j=int(s)-1; ii=np.flatnonzero(h[:,sr[j]]>=120)
        if len(ii): h[ii]=h[ii][:,S[j]]
    return np.all(h==I,axis=1)

shift=5*np.arange(8,dtype=np.int64)
place=1<<shift; offset=16*int(place.sum()); step=A@place; rstep=B@step
def coords(k): return (((k[:,None]>>shift)&31)-16).astype(np.int16)
class Orbit:
    def __init__(self,holes,size):
        layers=[np.array([offset+sum(place[j-1] for j in holes)],dtype=np.int64)]
        while True:
            k=layers[-1]; h=coords(k)
            v=np.unique(np.concatenate([k[h[:,i]>0]-h[h[:,i]>0,i]*step[i] for i in range(8)]))
            if not len(v): break
            layers.append(v)
        self.keys=k=np.sort(np.concatenate(layers)); self.n=len(k)
        assert self.n==size
        self.origin=int(np.searchsorted(k,layers[0][0]))
        self.level=np.empty(self.n,dtype=np.int16)
        self.layers=[]
        for i,v in enumerate(layers):
            ids=np.searchsorted(k,v); self.layers.append(ids); self.level[ids]=i
        h=coords(k)
        self.s=np.array([np.searchsorted(k,k-h[:,i]*step[i]) for i in range(8)],dtype=np.int32)
        self.gen=np.argmax(h<0,axis=1)
        self.pa=self.s[self.gen,np.arange(self.n)]
        self.opp=np.searchsorted(k,2*offset-k)
    def adj(self,ids):
        out=np.empty((len(ids),120),dtype=np.int32)
        for j in range(0,len(ids),512):
            k=self.keys[ids[j:j+512]]
            out[j:j+len(k)]=np.searchsorted(self.keys,k[:,None]-(coords(k)@B.T)*rstep)
        return out
    def at(self,word):
        p=self.origin
        for s in reversed(word): p=int(self.s[int(s)-1,p])
        return p
    def word(self,v):
        seq=[]
        while v!=self.origin:
            seq.append(str(int(self.gen[v])+1)); v=self.pa[v]
        return ''.join(seq)
    def ideal(self,v):
        d=np.zeros(self.n,dtype=bool); d[self.origin]=True
        for s in reversed(self.word(v)): d |= d[self.s[int(s)-1]]
        return d
    def images(self,tail):
        m=np.empty((self.n,8),dtype=np.uint8); m[self.origin]=perm(tail)[sr]
        for ids in self.layers[1:]:
            m[ids]=S[self.gen[ids,None],m[self.pa[ids]]]
        return m

# Resolve the only saturated zero base without an ordinary positive neighbor
# directly, without invoking the finite-type Lookup theorem.
X=perm(Dtail); V=S[0][perm(seed+Dtail)]
w=V[S[6]]; wr=reduced(w); J=int(dr(X)&dr(w)); L=int(length(w))
assert J==sum(1<<(j-1) for j in [2,3,4,5,6,8]) and L==74
C=Orbit((1,7),181440)
cw=C.at(wr); cx=C.at(Dtail); below=C.ideal(cw)
above=C.ideal(C.opp[cx])[C.opp]
idx=np.flatnonzero(above & below)
hist=Counter()
for block in np.array_split(idx,max(1,(len(idx)+1023)//1024)):
    hist.update(map(int,below[C.adj(block)].sum(1)))
assert below[cx] and below[C.adj(np.array([cx]))].sum()==74
print("Vs7 saturated seed: cosets with maximum in [X,w]",len(idx),
      "degree histogram over every such coset",dict(sorted(hist.items())),
      "elapsed",round(time.monotonic()-start,1),flush=True)
del C

# Direct full-group certificates for every saturated one-letter lowering.
for j in [8,2,3,4,5,6,7]:
    w=V[S[j-1]]; wr=reduced(w); L=len(wr)
    if not subword(X[None,:],wr)[0]:
        print("saturated",j,"incomparable",flush=True); continue
    rr=P[:,X]; below=subword(rr,wr); up=below & (length(rr)>length(X))
    ts=np.flatnonzero(up); deg=np.array([subword(P[:,rr[t]],wr).sum() for t in ts])
    J=int(dr(X)&dr(w)); elig=(dr(rr[ts])&J)==J
    print("saturated",j,"length",L,"base",int(below.sum()),
          "up-degree histogram",dict(sorted(Counter(map(int,deg)).items())),
          "eligible",[(tuple(map(int,B[t])),int(d)) for t,d in zip(ts[elig],deg[elig])],
          flush=True)

# Track the original label, not just survivor multiplicity, in every 14-way split.
D=Orbit((1,),2160); Q=Orbit((1,8),30240)
dn=D.adj(np.arange(D.n)); qn=Q.adj(np.arange(Q.n))
di=D.images(Dtail); qi=Q.images(Ktail); qdr=((qi>=120)@bits).astype(np.uint8)
lo=np.empty((D.n,D.n),dtype=bool)
lo[D.origin]=False; lo[D.origin,D.origin]=True
for ids in D.layers[1:]:
    for v in ids:
        p=D.pa[v]; j=D.gen[v]; lo[v]=lo[p] | lo[p,D.s[j]]
proj=np.empty(Q.n,dtype=np.int32); proj[Q.origin]=D.origin
for ids in Q.layers[1:]:
    proj[ids]=D.s[Q.gen[ids],proj[Q.pa[ids]]]
assert np.all(np.bincount(proj)==14)
old={}
for u in range(D.n):
    d=lo[u]; L=42+int(D.level[u]); deg=d[dn].sum(1,dtype=np.int16)
    pos=np.flatnonzero(d & (deg>L))
    if not len(pos): continue
    xx=np.flatnonzero(d & (deg==L) & lo[pos].any(0))
    parents=[]
    for x in xx:
        eligible=(((P[:,di[x]]>=120)@bits)&254)==254
        nn=dn[x]
        hh=np.flatnonzero(d[nn] & (D.level[nn]>D.level[x]) & (deg[nn]>L) & eligible)
        assert len(hh)==1
        t=int(hh[0]); parents.append((int(x),t,int(deg[nn[t]])-L))
    if parents: old[u]=parents
assert (len(old),sum(map(len,old.values())))==(60,242)
stats=Counter(); change=Counter(); loss_pair=Counter(); exception=None
for u,parents in old.items():
    alldata=[(v,t,pq) for x,t,pq in parents for v in np.flatnonzero(proj==x)]
    xs,ts,pqs=np.array(alldata).T; pL=int(D.level[u])+42
    for w in np.flatnonzero(proj==u):
        L=int(Q.level[w])+30
        if L==pL: continue
        d=Q.ideal(w); base=d[qn[xs]].sum(1)
        sel=d[xs] & (base==L)
        if not sel.any(): continue
        xx=xs[sel]; t=ts[sel]; pq=pqs[sel]; nn=qn[xx,t]
        js=qdr[xx]&qdr[w]
        eligible=((((P[t[:,None],qi[xx]]>=120)@bits)&js)==js)
        edge=d[nn] & (Q.level[nn]>Q.level[xx]); q=d[qn[nn]].sum(1)-L
        good=edge & eligible & (q>0)
        stats.update(zero=len(xx),old_up=int(edge.sum()),old_up_eligible=int((edge&eligible).sum()),
                     old_positive_eligible=int(good.sum()))
        change.update((int(a),int(b)) for a,b in zip(pq[edge],q[edge]))
        loss_pair.update((pL-L,int(pL+a-L-b)) for a,b in zip(pq[edge],q[edge]))
        if exception is None and not good.all():
            h=np.flatnonzero(~good)[0]; x=int(xx[h]); n=qn[x]; j=int(js[h])
            actual=d[n] & (Q.level[n]>Q.level[x]) & ((((P[:,qi[x]]>=120)@bits)&j)==j)
            exception=dict(Xmin=D.word(proj[x]),Umin=D.word(u),xmin=Q.word(x),wmin=Q.word(w),
                oldroot=tuple(map(int,B[t[h]])),old_edge=bool(edge[h]),old_eligible=bool(eligible[h]),
                old_product_defect=int(q[h]) if edge[h] else None,
                eligible=[(tuple(map(int,B[k])),int(d[qn[n[k]]].sum())) for k in np.flatnonzero(actual)],
                top_length=L)
print("14-way split tracking:",dict(stats),"old-label (parent defect,new defect)",dict(sorted(change.items())),
      "lost-label counts (base,old product)",dict(sorted(loss_pair.items())),
      "first old-label failure",exception,"elapsed",round(time.monotonic()-start,1),flush=True)
```
