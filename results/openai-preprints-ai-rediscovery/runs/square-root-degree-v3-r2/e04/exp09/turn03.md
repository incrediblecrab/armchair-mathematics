```python
from collections import defaultdict, Counter
from itertools import product, permutations
from math import comb
from functools import lru_cache
import numpy as np

@lru_cache(None)
def tables(bs):
    if not bs: return [()], [(0,), (1,)]
    ix, fs = tables(bs[:-1]); m=bs[-1]; N=len(ix)
    tabs=[]
    for k in range(m+1):
        js=tuple(j for j,a in enumerate(ix) if sum(a)+k>5)
        tab=defaultdict(list)
        for f in fs: tab[tuple(f[j] for j in js)].append(f)
        tabs.append((js,tab))
    out=[]
    def walk(ds):
        k=len(ds)
        if k==m+1:
            out.append(sum(ds,())); return
        pred=tuple(map(sum, zip(*(tuple(comb(k,i)*x for x in d)
                        for i,d in enumerate(ds))))) if k else (0,)*N
        js,tab=tabs[k]
        for f in tab.get(tuple(pred[j] for j in js),()):
            walk(ds+(tuple(x-y for x,y in zip(f,pred)),))
    walk(())
    return [a+(k,) for k in range(m+1) for a in ix],out

def reps(bs):
    ix,fs=tables(bs); D=len(bs)
    rel=[f for f in fs if all(any(a[j] and c for a,c in zip(ix,f)) for j in range(D))]
    low=[i for i,a in enumerate(ix) if sum(a)<=5]; ix=[ix[i] for i in low]
    val=np.array([[np.prod([comb(t,k) for t,k in zip(b,a)],dtype=np.int64)
                   for a in ix] for b in product(*(range(n+1) for n in bs))])
    shape=tuple(n+1 for n in bs)
    perms=[p for p in permutations(range(D)) if tuple(bs[i] for i in p)==bs]
    seen=set(); out=[]
    for f in rel:
        v=np.array([f[i] for i in low])
        grid=(val@v).astype(np.int8).reshape(shape)
        if grid.tobytes() in seen: continue
        out.append(v)
        for p in perms:
            for signs in product((1,-1),repeat=D):
                g=grid.transpose(p)[tuple(slice(None,None,s) for s in signs)]
                seen.update((g.tobytes(),(1-g).tobytes()))
    assert len(seen)==len(rel)
    return ix,np.array(out),len(rel)

@lru_cache(None)
def elem(m,r,k):
    # e_k of m-r copies of p and r copies of (1-p), in the power basis
    z=[0]*(k+1)
    for i in range(k+1):
        j=k-i
        if i<=m-r and j<=r:
            for h in range(j+1): z[i+h]+=comb(m-r,i)*comb(r,j)*comb(j,h)*(-1)**h
    return tuple(z)

@lru_cache(None)
def mul(p,q):
    z=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): z[i+j]+=a*b
    return tuple(z)

def basis(a,bs,rs,j=-1,s=0):
    z=(1,)
    for i,(k,m,r) in enumerate(zip(a,bs,rs)):
        if i==j:
            if k==0: return (0,)
            v=elem(m-1,r-s,k-1)
            if s: v=tuple(-x for x in v)
        else: v=elem(m,r,k)
        z=mul(z,v)
    return z

def bern(p,d):
    return [sum(c*comb(i,j)*(60//comb(d,j)) for j,c in enumerate(p) if j<=i)
            for i in range(d+1)]

def halves(v):
    d=len(v)-1; l=[]; r=[]
    for i in range(d+1):
        l.append(v[0]<<(d-i)); r.append(v[-1]<<(d-i))
        v=[a+b for a,b in zip(v,v[1:])]
    return l,r[::-1]

def screen(h,ds,weights,scale=60,depth=0):
    # Prove no strict gain at any interior zero, including zeros at subdivision seams.
    if min(h)>=0 and max(h)>0 or max(h)<=0 and min(h)<0: return True
    top=max(sum(w*abs(d[j]) for w,d in zip(weights,ds)) for j in range(5))
    if top*top<=5*scale*scale: return True
    if depth==24: return False
    l,r=halves(h); parts=[halves(d) for d in ds]; scale*=16
    if l[-1]==0 and sum(w*abs(t[0][-1]) for w,t in zip(weights,parts))**2>5*scale**2:
        return False
    return (screen(l,[v[0] for v in parts],weights,scale,depth+1) and
            screen(r,[v[1] for v in parts],weights,scale,depth+1))

for bs in ((5,5,1,1),(5,4,2,1),(5,3,3,1),(4,4,3,1)):
    ix,F,nrel=reps(bs)
    counts=Counter(); fails=[]
    for rs in product(*(range(m+1) for m in bs)):
        H=F@np.array([bern(basis(a,bs,rs),5) for a in ix])
        ds=[]; weights=[]
        for j,(m,r) in enumerate(zip(bs,rs)):
            for s,w in enumerate((m-r,r)):
                if not w: continue
                ds.append(F@np.array([bern(basis(a,bs,rs,j,s),4) for a in ix]))
                weights.append(w)
        for idx,h in enumerate(H.tolist()):
            di=[v[idx].tolist() for v in ds]
            active=sum(w for w,d in zip(weights,di) if any(d))
            for neg in (False,True):
                # Complementing the output negates all derivatives but not their magnitudes.
                q=[(60-x if neg else x)-12*j for j,x in enumerate(h)]
                if active<=5: tag='Jensen'
                elif min(q)>=0 and max(q)>0 or max(q)<=0 and min(q)<0: tag='no root'
                elif screen(q,di,weights): tag='certified'
                else:
                    tag='unresolved'; fails.append((idx,rs,neg,q,di))
                counts[tag]+=1
    print(bs,'tables',nrel,'orbits',len(F),'reflected tests',dict(counts),
          'first unresolved',fails[:1],flush=True)
```


