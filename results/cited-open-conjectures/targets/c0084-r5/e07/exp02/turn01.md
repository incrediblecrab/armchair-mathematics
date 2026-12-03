```python
import os, tempfile
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np

out = tempfile.mkdtemp(prefix="e8_lookup_")
A = 2*np.eye(8, dtype=np.int16)
for i,j in [(1,3),(3,4),(2,4),(4,5),(5,6),(6,7),(7,8)]:
    A[i-1,j-1] = A[j-1,i-1] = -1
E = np.eye(8, dtype=np.int16)
roots = list(map(tuple,E))
seen = set(roots)
for b in roots:
    for i,c in enumerate(A @ b):
        if c:
            v = list(b); v[i] -= c; v = tuple(v)
            if v not in seen:
                seen.add(v); roots.append(v)
B = np.array(sorted((b for b in roots if min(b)>=0),key=lambda b:(sum(b),b)),dtype=np.int16)
assert B.shape == (120,8)
R = np.concatenate((B,-B))
rid = {tuple(b):i for i,b in enumerate(R)}
P = np.array([[rid[tuple(v)] for v in R-(R@A@b)[:,None]*b] for b in B],dtype=np.uint8)
sr = np.array([rid[tuple(e)] for e in E])
bits = 1 << np.arange(8)
def pack(x):
    return np.packbits(x,axis=-1,bitorder="little")
def unpack(x,n):
    return np.unpackbits(x,axis=-1,count=n,bitorder="little").view(np.bool_)

class Quot:
    def __init__(self,K):
        self.K = K
        lam = tuple(int(i not in K) for i in range(8))
        weights = [lam]; ix = {lam:0}
        parent=[0]; gen=[-1]; lens=[0]; rows=[]
        adj = [list(np.flatnonzero(A[i]<0)) for i in range(8)]
        for k,v in enumerate(weights):
            row=[]
            for i,c in enumerate(v):
                if not c:
                    row.append(k); continue
                z=list(v); z[i]=-c
                for j in adj[i]: z[j]+=c
                z=tuple(z); h=ix.get(z)
                if h is None:
                    assert c>0
                    h=len(weights); ix[z]=h; weights.append(z)
                    parent.append(k); gen.append(i); lens.append(lens[k]+1)
                row.append(h)
            rows.append(row)
        n=self.n=len(weights)
        self.opp=np.array([ix[tuple(-c for c in v)] for v in weights],dtype=np.int32)
        self.S=S=np.array(rows,dtype=np.int32).T.copy()
        self.pa=np.array(parent,dtype=np.int32); self.g=np.array(gen,dtype=np.int8)
        self.l=np.array(lens,dtype=np.int16)
        N=self.N=np.empty((n,120),dtype=np.int32)
        for t,b in enumerate(B):
            if b.sum()==1: N[:,t]=S[b.argmax()]
            else:
                i=int(np.flatnonzero(A@b>0)[0]); h=int(P[sr[i],t])
                assert h<t
                N[:,t]=S[i,N[S[i],h]]
        rho=np.ones(8,dtype=np.int16); im=sr.copy(); tail=[]
        while any(rho[i]>0 for i in K):
            i=next(i for i in K if rho[i]>0)
            rho-=rho[i]*A[i]; im=P[sr[i],im]; tail.append(i)
        self.tail=''.join(str(i+1) for i in reversed(tail)); self.k=len(tail)
        self.im=np.empty((n,8),dtype=np.uint8); self.im[0]=im
        self.lo=np.empty((n,(n+7)//8),dtype=np.uint8)
        self.lo[0]=0; self.lo[0,0]=1
        for v in range(1,n):
            p=parent[v]; i=gen[v]
            self.im[v]=P[sr[i],self.im[p]]
            d=unpack(self.lo[p],n)
            self.lo[v]=pack(d | d[S[i]])
        self.dr=((self.im>=120)@bits).astype(np.uint8)
    def word(self,v):
        q=[]
        while v:
            q.append(str(int(self.g[v])+1)); v=self.pa[v]
        return ''.join(q)
    def idx(self,word):
        v=0
        for s in reversed(word): v=self.S[int(s)-1,v]
        return v
    def ideal(self,v): return unpack(self.lo[v],self.n)
    @lru_cache(None)
    def product_descents(self,x):
        return ((P[:,self.im[x]]>=120)@bits).astype(np.uint8)

D=Quot(tuple(range(1,8)))
assert (D.n,D.k)==(2160,42)
old=defaultdict(list)
for u in range(D.n):
    d=D.ideal(u); L=int(D.l[u])+42
    deg=d[D.N].sum(1,dtype=np.int16)
    pos=d & (deg>L)
    if pos.any():
        zero=np.flatnonzero(d & (deg==L))
        hit=(D.lo[D.opp[zero]] & pack(pos[D.opp])).any(1)
        if hit.any(): old[u]=zero[hit].tolist()
assert (len(old),sum(map(len,old.values())))==(60,242)
pairs=np.array([(x,u) for u,xx in old.items() for x in xx],dtype=np.int32)
np.savez(os.path.join(out,"parents.npz"),A=A,B=B,P=P,sr=sr,pairs=pairs,
         words=np.array([D.word(v) for v in range(D.n)]),tail=D.tail,
         simple=D.S,adj=D.N,lo=D.lo,lens=D.l,images=D.im)
print("parent data:",out,"old tops/pairs",len(old),len(pairs),flush=True)

Q=Quot(tuple(range(1,7)))
assert (Q.n,Q.k)==(30240,30)
proj=np.zeros(Q.n,dtype=np.int32)
for v in range(1,Q.n): proj[v]=D.S[Q.g[v],proj[Q.pa[v]]]
fib=[[] for _ in range(D.n)]
for v,u in enumerate(proj): fib[u].append(v)
assert all(len(f)==14 for f in fib)

stats=Counter(); survivors=Counter(); cutoff=Counter(); best=None; bestkey=None
def record(x,w,u,ideal,deg,L):
    n=Q.N[x]; up=ideal[n] & (Q.l[n]>Q.l[x])
    J=int(Q.dr[x]&Q.dr[w])
    eligible=up & ((Q.product_descents(x)&J)==J)
    pos=up & (deg[n]>L)
    entries=lambda mask:[(tuple(map(int,B[t])),int(deg[n[t]])) for t in np.flatnonzero(mask)]
    return dict(Xmin=D.word(proj[x]),Umin=D.word(u),Dtail=D.tail,
                xmin=Q.word(x),wmin=Q.word(w),Ktail=Q.tail,
                J=[i+1 for i in range(8) if J>>i&1],
                lengths=(int(Q.l[x])+Q.k,L),base_degree=int(deg[x]),
                upward=int(up.sum()),positive_upward=int(pos.sum()),
                eligible_root_degrees=entries(eligible),
                first_positive=entries(pos)[:1])

for u,xx in old.items():
    allx=np.array([x for X in xx for x in fib[X]],dtype=np.int32)
    parent_len=int(D.l[u])+42
    pm=D.ideal(u)[D.N[proj[allx]]]
    assert (pm.sum(1)==parent_len).all()
    for w in fib[u]:
        L=int(Q.l[w])+Q.k
        if L==parent_len: continue
        assert L<parent_len
        ideal=Q.ideal(w); here=ideal[allx]; xs=allx[here]
        stats["comparable"]+=len(xs)
        if not len(xs): continue
        labels=ideal[Q.N[xs]]
        assert not (labels & ~pm[here]).any()
        lost=(pm[here] & ~labels).sum(1)
        base=labels.sum(1)
        assert np.array_equal(base-L,parent_len-L-lost)
        xs=xs[base==L]; stats["zero"]+=len(xs)
        if not len(xs): continue
        deg=ideal[Q.N].sum(1,dtype=np.int16)
        positive=ideal & (deg>L)
        decisive=(Q.lo[Q.opp[xs]] & pack(positive[Q.opp])).any(1)
        stats["decisive"]+=int(decisive.sum())
        for x in xs[decisive]:
            n=Q.N[x]
            up=ideal[n] & (Q.l[n]>Q.l[x])
            pos=up & (deg[n]>L)
            J=int(Q.dr[x]&Q.dr[w])
            elig=up & ((Q.product_descents(x)&J)==J)
            k=int((pos & elig).sum())
            survivors[k]+=1; cutoff[parent_len-L]+=1
            key=(-k,int(pos.sum())-k,-int(elig.sum()))
            if bestkey is None or key>bestkey:
                bestkey=key; best=record(int(x),w,u,ideal,deg,L)
                z=np.flatnonzero(positive & Q.ideal(Q.opp[x])[Q.opp])[0]
                best.update(witness_min=Q.word(z),witness_degree=int(deg[z]))
print("14-by-13 fiber splits:",dict(stats),"survivors:",dict(sorted(survivors.items())),
      "decisive by top drop:",dict(sorted(cutoff.items())),flush=True)
print("strongest split:",best,flush=True)

seed="34562453413245676543245613452431"
u=D.idx(seed); v=int(D.S[0,u]); assert D.l[v]==D.l[u]+1
x=max(fib[0],key=Q.l.__getitem__)
ww=[w for w in fib[v] if Q.l[w]+Q.k==D.l[v]+42-1]; assert len(ww)==1
w=ww[0]; L=int(Q.l[w])+Q.k
ideal=Q.ideal(w); assert ideal[x]
deg=ideal[Q.N].sum(1,dtype=np.int16)
pdeg=D.ideal(v)[D.N[0]].sum()
print("saturated seed b=8:",record(x,w,v,ideal,deg,L),
      "parent V degree at X:",int(pdeg),"labels lost:",int(pdeg-deg[x]),
      "degree at s1 X:",int(deg[Q.S[0,x]]),flush=True)
```
