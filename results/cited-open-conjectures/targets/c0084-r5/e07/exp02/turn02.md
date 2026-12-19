```python
import os, tempfile, time
from pathlib import Path
from collections import Counter

work = Path(tempfile.mkdtemp(prefix="lookup_e8_short_"))
engine = r'''
import numpy as np
from functools import lru_cache

A=2*np.eye(8,dtype=np.int16)
for i,j in [(1,3),(3,4),(2,4),(4,5),(5,6),(6,7),(7,8)]:
    A[i-1,j-1]=A[j-1,i-1]=-1
E=np.eye(8,dtype=np.int16)
roots=list(map(tuple,E)); seen=set(roots)
for b in roots:
    for i,c in enumerate(A@b):
        z=list(b); z[i]-=c; z=tuple(z)
        if z not in seen: seen.add(z); roots.append(z)
B=np.array(sorted((b for b in roots if min(b)>=0),key=lambda b:(sum(b),b)),dtype=np.int16)
R=np.vstack((B,-B)); rid={tuple(b):i for i,b in enumerate(R)}
P=np.array([[rid[tuple(z)] for z in R-(R@A@b)[:,None]*b] for b in B],dtype=np.uint8)
sr=np.array([rid[tuple(e)] for e in E])
S=P[sr]; identity=np.arange(240,dtype=np.uint8); bits=1<<np.arange(8)
assert P.shape==(120,240)
Dtail="876543245678765432456765432456543245432432"
seed="34562453413245676543245613452431"
def perm(word):
    g=identity
    for s in word: g=g[S[int(s)-1]]
    return g
def length(g): return int((g[:120]>=120).sum())
def inverse(g): return np.argsort(g,axis=-1).astype(np.uint8)
def desc(g): return int((g[sr]>=120)@bits)
def factors(depth):
    qq=[("",identity)]; seen={identity.tobytes()}
    for word,g in qq:
        if len(word)==depth: break
        for i in range(1,8):
            h=g[S[i]]
            if h.tobytes() not in seen:
                seen.add(h.tobytes()); qq.append((word+str(i+1),h))
    return qq

# Encode orbit weights by their eight integral Dynkin coordinates.
shifts=4*np.arange(8,dtype=np.int64)
place=1<<shifts
offset=8*int(place.sum())
step=A@place
rstep=B@step
def coords(keys): return (((keys[:,None]>>shifts)&15)-8).astype(np.int16)
class Orbit:
    def __init__(self,c):
        layers=[np.array([offset+place[c]],dtype=np.int64)]
        while True:
            z=layers[-1]; h=coords(z)
            v=np.unique(np.concatenate([z[h[:,i]>0]-h[h[:,i]>0,i]*step[i] for i in range(8)]))
            if not len(v): break
            layers.append(v)
        self.keys=k=np.sort(np.concatenate(layers)); self.n=len(k)
        assert self.n==[2160,17280,69120,483840,241920,60480,6720,240][c]
        h=coords(k)
        self.s=np.array([np.searchsorted(k,k-h[:,i]*step[i]) for i in range(8)],dtype=np.int32)
        self.origin=int(np.searchsorted(k,layers[0][0]))
        self.c=c; self.reset()
    def reset(self):
        self.slot=np.full(self.n,-1,dtype=np.int32)
        self.table=np.empty((min(128,self.n),120),dtype=np.int32); self.used=0
    def ix(self,isim):
        return np.searchsorted(self.keys,offset+R[isim,self.c]@place)
    @lru_cache(maxsize=256)
    def packed_ideal(self,v):
        # A reduced expression of the minimal representative, stripped on the left.
        seq=[]; p=v
        while p!=self.origin:
            h=int(self.keys[p])
            i=next(i for i in range(8) if ((h>>(4*i))&15)<8)
            seq.append(i); p=int(self.s[i,p])
        d=np.zeros(self.n,dtype=np.bool_); d[p]=True
        for i in reversed(seq): d |= d[self.s[i]]
        return np.packbits(d,bitorder="little")
    def adjacent(self,v):
        slots=self.slot[v]
        if (slots<0).any():
            missing=np.unique(v[slots<0])
            if self.used+len(missing)>48000 and self.used>24000:
                self.reset(); missing=np.unique(v)
            end=self.used+len(missing)
            if end>len(self.table):
                new=np.empty((min(self.n,max(end,2*len(self.table))),120),dtype=np.int32)
                new[:self.used]=self.table[:self.used]; self.table=new
            for j in range(0,len(missing),512):
                m=missing[j:j+512]; keys=self.keys[m]
                prod=keys[:,None]-(coords(keys)@B.T)*rstep
                self.table[self.used+j:self.used+j+len(m)]=np.searchsorted(self.keys,prod)
            self.slot[missing]=np.arange(self.used,end); self.used=end
            slots=self.slot[v]
        return self.table[slots]
@lru_cache(None)
def orbit(c): return Orbit(c)

class Top:
    def __init__(self,w):
        self.w=w; self.L=length(w); self.dr=desc(w); self.tests=[]
        isim=inverse(w)[sr]
        # Bruhat order via all maximal-parabolic projections outside D_R(w)
        # (BB, Thm. 2.6.1); the top is maximal for D_R(w).
        for c in sorted((i for i in range(8) if not self.dr>>i&1),
                        key=lambda i:[2160,17280,69120,483840,241920,60480,6720,240][i]):
            o=orbit(c); k=int(o.ix(isim))
            d=np.unpackbits(o.packed_ideal(k),count=o.n,bitorder="little").view(np.bool_)
            self.tests.append((o,d))
    def inside(self,isim):
        a=np.ones(len(isim),dtype=np.bool_)
        for o,d in self.tests: a &= d[o.ix(isim)]
        return a
    def labels(self,isim):
        a=np.ones((len(isim),120),dtype=np.bool_)
        for o,d in self.tests: a &= d[o.adjacent(o.ix(isim))]
        return a

def investigate(top,gs,ivs,parent_labels=None,parent_L=None):
    here=np.flatnonzero(top.inside(ivs[:,sr]))
    d=top.labels(ivs[here][:,sr]); base=d.sum(1)
    if parent_labels is not None:
        pm=parent_labels[here]
        assert not (d & ~pm).any()
        assert np.array_equal(base-top.L,pm.sum(1)-parent_L+(parent_L-top.L)-(pm & ~d).sum(1))
    assert np.all(base>=top.L)
    sel=(base==top.L); z=here[sel]
    up=d[sel] & (ivs[z,:120]<120)
    i,t=np.nonzero(up)
    js=((gs[z][:,sr]>=120)@bits)&top.dr
    eligible=(((P[t[:,None],gs[z[i]][:,sr]]>=120)@bits)&js[i])==js[i]
    ys=ivs[z[i,None],P[t[:,None],sr]]
    assert top.inside(ys).all()
    deg=np.empty(len(i),dtype=np.int16)
    for k in range(0,len(i),1024): deg[k:k+1024]=top.labels(ys[k:k+1024]).sum(1)
    assert np.all(deg>=top.L)
    return here,base,z,js,i,t,eligible,deg

def greedy_inside(gs,word):
    # Independent full-group subword test, using a reduced word for the top.
    h=inverse(gs)
    for s in word:
        j=int(s)-1; ii=np.flatnonzero(h[:,sr[j]]>=120)
        if len(ii): h[ii]=h[ii][:,S[j]]
    return np.all(h==identity,axis=1)
def reduced(g):
    seq=[]
    while length(g):
        i=int(np.flatnonzero(g[sr]>=120)[0])
        seq.append(str(i+1)); g=g[S[i]]
    return ''.join(reversed(seq))
'''
(work/"engine.py").write_text(engine)
print("Engine:",str(work),flush=True)
exec(engine)
X=perm(Dtail); U=perm(seed+Dtail); V=U[S[0]] if False else S[0][U]
assert (length(X),length(U),length(V))==(42,74,75)
gs=X[None,:]; ivs=inverse(gs)
parent=Top(V); pm=parent.labels(ivs[:,sr]); assert parent.inside(ivs[:,sr])[0]
counts={j:Counter() for j in (1,2,3)}; basehist={j:Counter() for j in (1,2,3)}
examples={}; saved=[]
bb=factors(3)[1:]; bb.sort(key=lambda t:(len(t[0]),t[0]!="8",t[0]))
start=time.monotonic()
for b,p in bb:
    w=V[p]; top=Top(w); L=top.L
    assert L==75-len(b) and length(S[0][w])==L-1
    here,base,z,js,i,t,el,deg=investigate(top,gs,ivs,pm,75)
    c=counts[len(b)]; c["tops"]+=1
    if not len(here):
        c["incomparable"]+=1
        if b=="8":
            print("b=8: X <= Vs8?",bool(greedy_inside(gs,reduced(w))[0]),
                  "failing fundamental projections",
                  [o.c+1 for o,d in top.tests if not d[int(o.ix(ivs[0,sr]))]],flush=True)
        continue
    basehist[len(b)][int(base[0])-L]+=1
    assert int(top.labels(inverse(S[0][X])[None,sr]).sum())==int(base[0])
    if not len(z): continue
    pos=deg>L; k=int((pos & el).sum()); c["zero"]+=1
    c["ordinary_positive_neighbor"]+=int(pos.any()); c["survivors_"+str(k)]+=1
    rec=dict(b=b,J=[j+1 for j in range(8) if int(js[0])>>j&1],L=L,
             parent_degree=int(pm.sum()),lost=int(pm.sum()-base[0]),base_degree=int(base[0]),
             upward=len(t),positive=int(pos.sum()),
             eligible=[(tuple(map(int,B[h])),int(v)) for h,v in zip(t[el],deg[el])],
             witness=next(((tuple(map(int,B[h])),int(v)) for h,v in zip(t[pos],deg[pos])),None))
    if (k,len(b)) not in examples: examples[k,len(b)]=rec
    if pos.any() and not k: saved.append(rec)
print("saturated seed, by top drop:",{j:dict(v) for j,v in counts.items()},
      "comparable base defects:",{j:dict(sorted(v.items())) for j,v in basehist.items()},
      "parent degree",int(pm.sum()),"elapsed",round(time.monotonic()-start,1),flush=True)
print("first example per (survivors,drop):",examples,"candidates:",saved[:3],flush=True)
```
