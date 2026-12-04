```python
from pathlib import Path
src = r'''
import itertools as it
from collections import Counter
from functools import lru_cache
from math import factorial, prod, comb
import numpy as np

@lru_cache(None)
def parts(n, cap=16):
    if n==0: return ((),)
    return tuple((i,)+p for i in range(min(n,cap),0,-1) for p in parts(n-i,i))

def z(p):
    return prod(i**v*factorial(v) for i,v in Counter(p).items())

def weak(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for d in weak(n-i,k-1):
                yield (i,)+d

class Orbits:
    def __init__(self,lens):
        self.k=k=sum(lens); m=16-k
        self.desc=B=[(d,p) for s in range(m+1) for d in weak(s,k) for p in parts(m-s)]
        self.di=di={b:i for i,b in enumerate(B)}
        self.sig=S=list(it.permutations(range(k)))
        self.si=si={s:i for i,s in enumerate(S)}
        K=[]
        for shifts in it.product(*(range(v) for v in lens)):
            r=[]; q=0
            for l,a in zip(lens,shifts):
                r.extend(q+(i+a)%l for i in range(l)); q+=l
            K.append(tuple(r))
        self.K=K
        def inv(r): return tuple(r.index(i) for i in range(k))
        def con(s,r,u): return tuple(r[s[i]] for i in u)
        smap=np.array([[si[con(s,r,inv(r))] for s in S] for r in K])
        dmap=np.array([[di[(tuple(d[i] for i in inv(r)),p)] for d,p in B] for r in K],dtype=np.int32)
        self.raw=np.full((len(S),len(B)),-1,dtype=np.int32)
        self.sw=[None]+list(it.combinations(range(k),2))
        def swap(s,ij):
            if ij is None: return s
            i,j=ij; t=list(s); t[i],t[j]=t[j],t[i]; return tuple(t)
        self.snext=np.array([[si[swap(s,ij)] for ij in self.sw] for s in S],dtype=np.int32)
        lo=0; RS=[]; RD=[]; SIZE=[]; PAR=[]
        dsizes=np.array([factorial(m)//z(p) for d,p in B],dtype=np.int64)
        dpar=np.array([(m-len(p))%2 for d,p in B],dtype=np.uint8)
        for h,s in enumerate(S):
            if self.raw[h,0]>=0: continue
            stab=smap[:,h]==h
            keys=np.min(dmap[stab],axis=0)
            rep,idx,num=np.unique(keys,return_inverse=True,return_counts=True)
            oi=(idx+lo).astype(np.int32)
            for a,r in enumerate(K): self.raw[smap[a,h],dmap[a]]=oi
            RS.append(np.full(len(rep),h,dtype=np.int32)); RD.append(rep)
            SIZE.append(dsizes[rep]*num*(len(K)//int(sum(stab))))
            spar=sum(x>y for i,x in enumerate(s) for y in s[i+1:])%2
            PAR.append(spar^dpar[rep]); lo+=len(rep)
        self.rs=np.concatenate(RS); self.rd=np.concatenate(RD)
        self.size=np.concatenate(SIZE); self.par=np.concatenate(PAR)
        assert np.min(self.raw)==0 and all(self.size[self.par==b].sum()==factorial(16)//2 for b in (0,1))
        self.id=self.raw[0,di[((0,)*k,(1,)*m)]]
        c=list(range(k)); q=0
        for l in lens:
            for i in range(l): c[q+i]=q+(i+1)%l
            q+=l
        self.c=self.raw[si[tuple(c)],di[((0,)*k,(1,)*m)]]
        self.moves=lru_cache(None)(self._moves)
    def _moves(self,v):
        d,p=self.desc[v]; f=Counter()
        def add(d,p,s,w):
            f[s,self.di[(tuple(d),tuple(sorted(p,reverse=True)))]]+=w
        for i,g in enumerate(d):
            for a in range(1,g+1):
                h=list(d); h[i]-=a
                add(h,p+(a,),0,g+1-a)
            for l,num in Counter(p).items():
                h=list(d); h[i]+=l; q=list(p); q.remove(l)
                add(h,q,0,(g+1)*l*num)
        for s,(i,j) in enumerate(self.sw[1:],1):
            for a in range(d[i]+1):
                for b in range(d[j]+1):
                    h=list(d); h[i]=a+d[j]-b; h[j]=b+d[i]-a
                    add(h,p,s,1)
        for i,l in enumerate(p):
            for a in range(1,l//2+1):
                add(d,p[:i]+p[i+1:]+(a,l-a),0,l if 2*a!=l else l//2)
            for j in range(i):
                add(d,p[:j]+p[j+1:i]+p[i+1:]+(l+p[j],),0,l*p[j])
        assert sum(f.values())==120
        return np.array([(a,b,w) for (a,b),w in f.items()],dtype=np.int32).T.copy()
    def nbr(self,u):
        a,b,w=self.moves(int(self.rd[u]))
        dest=self.raw[self.snext[self.rs[u],a],b]
        f=Counter()
        for v,h in zip(dest,w): f[int(v)]+=int(h)
        return f
    def rows(self,u):
        return {v:w*int(self.size[u])//int(self.size[v]) for v,w in self.nbr(u).items()}
    def pins(self):
        bad=set()
        for u in (self.id,self.c):
            for v in self.nbr(u): bad.update(self.nbr(v))
        bad.difference_update((self.id,self.c))
        return bad,{int(self.id),int(self.c)}
'''
Path("pinorbits.py").write_text(src)
exec(src)
for ls in [(5,), (4,2)]:
    O=Orbits(ls)
    bad,pins=O.pins()
    assert len(bad)==(46 if ls==(5,) else 86)
    for i in pins:
        for d in O.nbr(i):
            assert sum(w*int(O.size[f]) for f,w in O.rows(d).items())==120*int(O.size[d])
    print(ls,"raw shape",O.raw.shape,"parities",np.bincount(O.par),"pins",pins,
          "forbidden",len(bad),"small odd rows (size <= 1,10,120,2000,20000)",
          [np.count_nonzero((O.par==1)&(O.size<=v)) for v in (1,10,120,2000,20000)],flush=True)
```
