```python
import tempfile, pathlib, os
work = pathlib.Path(tempfile.mkdtemp(prefix="iu13_"))
print("Work directory:", work, flush=True)
src = r'''
import numpy as np
from math import comb
from pathlib import Path
from time import monotonic
ROOT = Path(__file__).parent

def make():
    H = 13
    u0 = np.arange(1 << H, dtype=np.int16)
    pre = np.zeros((H+1,len(u0)), dtype=np.int8)
    for h in range(1,H+1):
        pre[h] = pre[h-1] + ((u0 >> (h-1)) & 1)
    peak = np.maximum.reduce([2*pre[h]-h for h in range(H+1)])
    k0 = pre[-1]
    ab = [(a,j-a) for j in range(6) for a in range(j+1)]
    prof = [(a,int(u),b,g) for g,(a,b) in enumerate(ab)
            for u in u0[peak >= np.maximum(2*a,2*k0+2*b-H)]]
    a,u,b,g = np.array(prof, dtype=np.int16).T
    k = k0[u]
    a,b = a.astype('i1'),b.astype('i1')
    D = np.empty((len(u0),len(u0)), dtype='i1')
    for start in range(0,len(u0),128):
        sl = slice(start,start+128)
        d = D[sl]
        d.fill(0)
        for h in range(1,H+1):
            np.maximum(d,pre[h,sl,None]+pre[h,None,:]-h,out=d)
    seen,rep,ids={},[],[]
    for i in range(len(u)):
        conf = D[u[i],u] < np.maximum(a[i]+a,k[i]+k+b[i]+b-H)
        assert not conf[i]
        key = np.packbits(conf,bitorder="little").tobytes()
        cl = seen.get(key)
        if cl is None:
            cl = len(rep)
            rep.append(i)
            seen[key] = cl
        ids.append(cl)
    del D
    rep=np.array(rep)
    arr=np.empty((len(rep),(len(rep)+7)//8),dtype='u1')
    for key,cl in seen.items():
        arr[cl]=np.packbits(np.unpackbits(np.frombuffer(key,dtype='u1'),bitorder='little')[rep],bitorder='little')
    del seen
    mult=np.zeros((len(rep),len(ab)), dtype=np.int32)
    np.add.at(mult,(ids,g),1)
    np.savez(ROOT/'graph',arr=arr,mult=mult,ab=ab,rep=rep,ids=ids,prof=prof)
    return len(prof),len(rep)

def load(p=10,q=10, mode='degree',seed=0):
    data=np.load(ROOT/'graph.npz')
    ab=data['ab']
    mult=data['mult']
    arr=data['arr']
    wt=mult @ np.array([comb(p,int(a))*comb(q,int(b)) for a,b in ab],dtype=np.int64)
    ix=np.flatnonzero(wt)
    full=np.unpackbits(arr[ix],axis=1,bitorder='little')[:,ix].T.copy()
    deg=full.sum(axis=1)
    rand=np.random.default_rng(seed).random(len(ix))
    if mode=='degree': perm=np.lexsort((rand,deg))
    elif mode=='wdeg': perm=np.lexsort((rand,deg/(wt[ix]**0.5)))
    elif mode=='weight': perm=np.lexsort((rand,deg,-wt[ix]))
    elif mode=='jitter': perm=np.argsort((deg+1)*np.exp((rand-.5)*.8))
    elif mode=='reverse': perm=np.lexsort((rand,-deg))
    else: raise ValueError(mode)
    rows=[]
    for i in perm:
        rows.append(int.from_bytes(np.packbits(full[i,perm],bitorder='little').tobytes(),'little'))
    vi=ix[perm]
    return vi,rows,list(map(int,wt[vi]))

def cover(rows,weights,active=None,record=False):
    rem=weights.copy()
    n=len(rows)
    active=(1<<n)-1 if active is None else active
    ub=0
    cliques=[]
    while active:
        candidates=active
        clique=[]
        val=None
        while candidates:
            bit=candidates&-candidates
            j=bit.bit_length()-1
            clique.append(j)
            candidates &= rows[j]
            if val is None or rem[j]<val:
                val=rem[j]
        ub+=val
        for j in clique:
            rem[j]-=val
            if rem[j]==0:
                active ^= 1<<j
        if record:
            cliques.append((clique,val))
    return ub,cliques

def S(d,k):
    return sum(comb(d,j) for j in range(k+1))

def P(p,q):
    return 2*max(S(p+2*i,i)*S(q+2*(6-i),6-i) for i in range(7))
'''
(work/'engine.py').write_text(src)
import sys, time
sys.path.insert(0,str(work))
import engine as e
t=time.monotonic()
print("profiles/classes:",e.make(),"sec",round(time.monotonic()-t,1),flush=True)
for p,q in ((2,2),(2,3),(2,4),(3,3),(8,12),(30,70)):
    for mode in ('degree','wdeg','weight'):
        t=time.monotonic()
        vi,rows,weights=e.load(p,q,mode)
        bound,_=e.cover(rows,weights)
        print((p,q),mode,"classes",len(vi),"edges",sum(r.bit_count() for r in rows)//2,
              "cover/P",bound,e.P(p,q),"sec",round(time.monotonic()-t,1),flush=True)
        del rows
```
