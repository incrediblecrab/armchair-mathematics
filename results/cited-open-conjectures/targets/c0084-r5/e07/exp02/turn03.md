```python
import time
from functools import lru_cache
from collections import Counter
import numpy as np

start = time.monotonic()
A = 2*np.eye(8, dtype=np.int16)
for i,j in [(1,3),(3,4),(2,4),(4,5),(5,6),(6,7),(7,8)]:
    A[i-1,j-1] = A[j-1,i-1] = -1
E = np.eye(8,dtype=np.int16)
roots = list(map(tuple,E)); seen = set(roots)
for b in roots:
    for i,c in enumerate(A@b):
        z=list(b); z[i]-=c; z=tuple(z)
        if z not in seen: seen.add(z); roots.append(z)
B=np.array(sorted((b for b in roots if min(b)>=0),key=lambda b:(sum(b),b)),dtype=np.int16)
R=np.vstack((B,-B)); rid={tuple(b):i for i,b in enumerate(R)}
P=np.array([[rid[tuple(z)] for z in R-(R@A@b)[:,None]*b] for b in B],dtype=np.uint8)
sr=np.array([rid[tuple(e)] for e in E]); S=P[sr]
I=np.arange(240,dtype=np.uint8); bits=1<<np.arange(8)
pc=np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
assert P.shape==(120,240)
def perm(word):
    g=I
    for s in word: g=g[S[int(s)-1]]
    return g
def inv(g): return np.argsort(g,axis=-1).astype(np.uint8)
def le(g): return (g[...,:120]>=120).sum(-1)
def dr(g): return (g[...,sr]>=120)@bits
def pack(a): return np.packbits(a,axis=-1,bitorder="little")
def counts(a): return pc[a].sum(-1,dtype=np.int16)
def reduced(g):
    seq=[]
    while np.any(g[sr]>=120):
        j=int(np.flatnonzero(g[sr]>=120)[0]); seq.append(str(j+1)); g=g[S[j]]
    return ''.join(reversed(seq))
def subword(gs,word):
    h=inv(gs)
    for s in word:
        j=int(s)-1; ii=np.flatnonzero(h[:,sr[j]]>=120)
        if len(ii): h[ii]=h[ii][:,S[j]]
    return np.all(h==I,axis=1)

shift=4*np.arange(8,dtype=np.int64); place=1<<shift
offset=8*int(place.sum()); step=A@place; rstep=B@step
def coords(k): return (((k[:,None]>>shift)&15)-8).astype(np.int16)
sizes=(2160,17280,69120,483840,241920,60480,6720,240)
class Orbit:
    def __init__(self,c):
        self.c=c; layers=[np.array([offset+place[c]],dtype=np.int64)]
        while True:
            k=layers[-1]; h=coords(k)
            v=np.unique(np.concatenate([k[h[:,i]>0]-h[h[:,i]>0,i]*step[i] for i in range(8)]))
            if not len(v): break
            layers.append(v)
        self.keys=k=np.sort(np.concatenate(layers)); assert len(k)==sizes[c]
        self.origin=int(np.searchsorted(k,layers[0][0]))
        self.level=np.empty(len(k),dtype=np.int16)
        for i,v in enumerate(layers): self.level[np.searchsorted(k,v)]=i
        h=coords(k)
        self.s=np.array([np.searchsorted(k,k-h[:,i]*step[i]) for i in range(8)],dtype=np.int32)
    def ix(self,isim):
        return np.searchsorted(self.keys,offset+R[isim,self.c]@place)
    def adj(self,ids):
        out=np.empty((len(ids),120),dtype=np.int32)
        for j in range(0,len(ids),512):
            k=self.keys[ids[j:j+512]]
            out[j:j+len(k)]=np.searchsorted(self.keys,k[:,None]-(coords(k)@B.T)*rstep)
        return out
    def strip(self,v):
        k=int(self.keys[v])
        i=next(i for i in range(8) if ((k>>(4*i))&15)<8)
        return i,int(self.s[i,v])
    def word(self,v):
        seq=[]
        while v!=self.origin:
            i,v=self.strip(v); seq.append(str(i+1))
        return ''.join(seq)
    @lru_cache(maxsize=384)
    def plo(self,v):
        seq=self.word(v); d=np.zeros(len(self.keys),dtype=bool); d[self.origin]=True
        for s in reversed(seq): d |= d[self.s[int(s)-1]]
        return pack(d)
@lru_cache(None)
def orbit(c): return Orbit(c)

D=orbit(0); nd=sizes[0]; dn=D.adj(np.arange(nd))
lo=np.zeros((nd,nd),dtype=bool); lo[D.origin,D.origin]=True
for v in np.argsort(D.level):
    if v!=D.origin:
        i,p=D.strip(v); lo[v]=lo[p] | lo[p,D.s[i]]
tail="876543245678765432456765432456543245432432"
@lru_cache(None)
def lift(v): return perm(D.word(v)+tail)
old={}
for u in range(nd):
    d=lo[u]; L=42+int(D.level[u]); deg=d[dn].sum(1,dtype=np.int16)
    pos=np.flatnonzero(d & (deg>L))
    if not len(pos): continue
    xx=np.flatnonzero(d & (deg==L) & lo[pos].any(0))
    if not len(xx): continue
    labels=[]
    for x in xx:
        eligible=(((P[:,lift(x)[sr]]>=120)@bits)&254)==254
        nn=dn[x]
        hh=np.flatnonzero(d[nn] & (D.level[nn]>D.level[x]) & (deg[nn]>L) & eligible)
        assert len(hh)==1
        labels.append(int(hh[0]))
    old[u]=list(zip(map(int,xx),labels))
assert (len(old),sum(map(len,old.values())))==(60,242)
F=[("",I)]; seen={I.tobytes()}
for word,g in F:
    if len(word)==2: break
    for j in range(1,8):
        h=g[S[j]]
        if h.tobytes() not in seen:
            seen.add(h.tobytes()); F.append((word+str(j+1),h))
assert Counter(map(lambda p:len(p[0]),F))=={0:1,1:7,2:27}
print("Recovered 242 unique old survivors; testing 287980 proposed short perturbations."
      if 242*35*34==287980 else ("Proposed perturbations",242*35*34),flush=True)

stats=Counter(); hist=Counter(); surv=Counter(); byab=Counter()
rankbest=None; best=None; bestdata=None
for ui,(u,parents) in enumerate(old.items(),1):
    U=lift(u); pL=int(le(U))
    src=[(x,ot,a,lift(x)[g]) for x,ot in parents for a,g in F]
    xs=np.stack([r[3] for r in src]); iv=inv(xs); lengths=le(xs); xdr=dr(xs)
    base_parent=np.array([lo[u,dn[r[0]]] for r in src])
    assert np.all(base_parent.sum(1)==pL)
    parentpack=pack(base_parent)
    owner,t=np.nonzero(base_parent & (iv[:,:120]<120))
    n=len(xs); m=len(t)
    oldlabel=np.array([r[1] for r in src],dtype=np.int16)
    al=np.array([len(r[2]) for r in src],dtype=np.int16)
    isim=np.vstack((iv[:,sr],iv[owner[:,None],P[t[:,None],sr]]))
    ydr=(P[t[:,None],xs[owner][:,sr]]>=120)@bits
    tables={}; masks={}
    def test(c,v):
        if (c,v) not in masks:
            o=orbit(c)
            if c not in tables:
                vv,idx=np.unique(o.ix(isim),return_inverse=True)
                tables[c]=(vv,idx,o.adj(vv))
            vv,idx,adj=tables[c]
            d=np.unpackbits(o.plo(v),count=sizes[c],bitorder="little").view(np.bool_)
            masks[c,v]=(d[vv][idx],pack(d[adj]),idx)
        return masks[c,v]
    def getlabels(tests,idx):
        out=np.full((len(idx),15),255,dtype=np.uint8)
        for inside,mask,loc in tests: out &= mask[loc[idx]]
        return out
    for b,g in F[1:]:
        w=U[g]; L=int(le(w)); wdr=int(dr(w)); assert L==pL-len(b)
        wiv=inv(w)[sr]
        tests=[test(j,int(orbit(j).ix(wiv))) for j in range(8) if not(wdr>>j&1)]
        inside=np.ones(n+m,dtype=bool)
        for ins,_,_ in tests: inside &= ins
        labs=getlabels(tests,np.arange(n)); base=counts(labs)
        assert not (labs & ~parentpack).any()
        assert np.all(base-L==pL-L-counts(parentpack & ~labs))
        assert np.all(base[inside[:n]]>=L)
        zero=inside[:n] & (base==L)
        stats['tested']+=n; stats['comparable']+=int(inside[:n].sum()); stats['zero']+=int(zero.sum())
        hist.update(map(int,base[inside[:n]]-L))
        if not zero.any(): continue
        present=((labs[owner,t>>3]>>(t&7))&1).astype(bool)
        assert np.array_equal(present,inside[n:])
        edge=np.flatnonzero(zero[owner] & present); who=owner[edge]; tt=t[edge]
        totals=np.bincount(who,minlength=n)
        assert np.all(totals[zero]==L-lengths[zero])
        deg=counts(getlabels(tests,n+edge)); assert np.all(deg>=L)
        js=xdr&wdr; eligible=(ydr[edge]&js[who])==js[who]
        pos=deg>L; good=pos & eligible
        npg=np.bincount(who[pos],minlength=n); nsg=np.bincount(who[good],minlength=n)
        neg=np.bincount(who[eligible],minlength=n)
        kept=np.bincount(who[good & (tt==oldlabel[who])],minlength=n)>0
        decisive=npg>0
        stats['decisive']+=int(decisive.sum())
        stats['decisive_old_label_not_a_survivor']+=int((decisive & ~kept).sum())
        stats['zero_without_ordinary_positive_neighbor']+=int((zero & ~decisive).sum())
        surv.update(map(int,nsg[decisive]))
        byab.update((int(k),len(b)) for k in al[decisive])
        for h in np.flatnonzero(decisive):
            key=(-int(nsg[h]),int(not kept[h]),int(npg[h]-nsg[h]),-int(neg[h]),-L)
            if rankbest is not None and key<=rankbest: continue
            rankbest=key; x,ot,a,_=src[h]; ee=(who==h)
            best=dict(Xmin=D.word(x),Umin=D.word(u),a=a,b=b,Dtail=tail,
                      J=[j+1 for j in range(8) if int(js[h])>>j&1],
                      lx=int(lengths[h]),L=L,parent_length=pL,lost=pL-int(base[h]),
                      base_degree=int(base[h]),old_root=tuple(map(int,B[ot])),
                      old_still_positive_eligible=bool(kept[h]),upward=int(totals[h]),
                      positive_upward=int(npg[h]),positive_eligible=int(nsg[h]),
                      eligible_root_degrees=[(tuple(map(int,B[k])),int(d))
                                             for k,d in zip(tt[ee&eligible],deg[ee&eligible])],
                      first_positive=tuple(map(int,B[tt[np.flatnonzero(ee&pos)[0]]])))
            bestdata=(xs[h].copy(),w.copy())
    if ui%10==0:
        print("tops",ui,"comparable",stats["comparable"],"zero",stats["zero"],
              "decisive",stats["decisive"],"counterexamples",surv[0],
              "elapsed",round(time.monotonic()-start,1),flush=True)
print("short-factor totals",dict(stats),"base defects",dict(sorted(hist.items())),
      "survivors",dict(sorted(surv.items())),"decisive by (len(a),len(b))",dict(sorted(byab.items())),
      flush=True)
print("strongest short perturbation",best,flush=True)
if bestdata is not None:
    x,w=bestdata; word=reduced(w); rr=P[:,x]
    assert len(word)==best['L'] and subword(x[None,:],word)[0]
    below=subword(rr,word); assert int(below.sum())==best['base_degree']
    up=below & (le(rr)>le(x)); rr=rr[up]
    full=np.array([int(subword(P[:,y],word).sum()) for y in rr])
    J=int(dr(x)&dr(w)); elig=(dr(rr)&J)==J
    exact=[(tuple(map(int,B[k])),int(d)) for k,d in zip(np.flatnonzero(up)[elig],full[elig])]
    assert exact==best['eligible_root_degrees'] and int((full>len(word)).sum())==best['positive_upward']
    print("Independent full-group greedy subword counts for strongest case: length",len(word),
          "base",int(below.sum()),"upward-degree histogram",dict(sorted(Counter(map(int,full)).items())),
          "eligible",exact,flush=True)
```
