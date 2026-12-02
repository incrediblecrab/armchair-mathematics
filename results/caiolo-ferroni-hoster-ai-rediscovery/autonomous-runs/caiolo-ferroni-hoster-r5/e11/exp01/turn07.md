```python
import itertools as it
import math
from collections import Counter
import numpy as np

# Canonicalize each ternary configuration by sending intrinsically selected
# projective frames to the coordinate frame, allowing either field automorphism.
F = range(9)
add = np.array([[(x%3+y%3)%3+3*((x//3+y//3)%3) for y in F] for x in F],np.uint8)
mul = np.array([[(x%3*(y%3)-x//3*(y//3))%3+3*((x%3*(y//3)+x//3*(y%3))%3)
                 for y in F] for x in F],np.uint8)
neg = np.array([(-x)%3+3*((-(x//3))%3) for x in F],np.uint8)
inv = np.array([0]+[np.flatnonzero(mul[x]==1)[0] for x in range(1,9)],np.uint8)
t = np.arange(9)
fr = mul[t,mul[t,t]]
P = np.array([v for v in it.product(F,repeat=3) if next((x for x in v if x),0)==1],np.uint8)
def enc(v):
    a,b,c=np.moveaxis(v.astype(np.int16),-1,0)
    return a+9*b+81*c
idx = np.full(729,-1,np.int16)
for s in range(1,9): idx[enc(mul[P,s])]=np.arange(91)
def dot(a,b):
    v=mul[a,b]
    return add[add[v[...,0],v[...,1]],v[...,2]]
def cross(a,b):
    i,j=[1,2,0],[2,0,1]
    return add[mul[a[...,i],b[...,j]],neg[mul[a[...,j],b[...,i]]]]
inc=dot(P[:,None,:],P[None,:,:])==0
nb=np.nonzero(inc)[1].reshape(91,10)
assert np.array_equal(inc,inc.T)
join=np.full((91,91),-1,np.int16)
for j,row in enumerate(nb): join[np.ix_(row,row)]=j
lines=[sum(1<<int(i) for i in row) for row in nb]
def pts(m): return np.array([i for i in range(91) if m>>i&1],np.int16)

def cases(kind):
    if kind=="B":
        base=sum(1<<i for i,v in enumerate(P) if max(v)<3)
        gs=[lambda a,b,c:(b,c,a),lambda a,b,c:(b,a,c),
            lambda a,b,c:(add[a,b],b,c),lambda a,b,c:(mul[2,a],b,c)]
    else:
        base=sum(1<<i for i,(a,b,c) in enumerate(P) if mul[a,c]==mul[b,b])
        gs=[lambda a,b,c:(add[add[a,mul[2,b]],c],add[b,c],c),
            lambda a,b,c:(mul[mul[4,4],a],mul[4,b],c),lambda a,b,c:(c,b,a)]
    gs.append(lambda a,b,c:fr[[a,b,c]])
    generators=np.array([idx[enc(np.array([g(*v) for v in P]))] for g in gs],np.uint8)
    queue=[np.arange(91,dtype=np.uint8)]; seen={queue[0].tobytes()}
    for h in queue:
        for v in generators[:,h]:
            k=v.tobytes()
            if k not in seen: seen.add(k); queue.append(v.copy())
    G=np.stack(queue)
    assert len(G)==(11232 if kind=="B" else 1440)
    L=join[G[:,nb[:,0]],G[:,nb[:,1]]]
    out={}
    for k in range(3):
        used=set()
        for choice in it.combinations(range(91),k):
            if choice in used: continue
            if k:
                ims=np.sort(L[:,choice],axis=1)
                used.update(map(tuple,np.unique(ims,axis=0)))
                fixed=np.flatnonzero(np.all(ims==choice,axis=1))
            else: used.add(()); fixed=np.arange(len(G))
            D=base
            for i in choice: D|=lines[i]
            def register(m,sub):
                if m not in out: out[m]=np.unique(G[np.ix_(sub,pts(m))].min(axis=0))
            register(D,fixed)
            usedpts=set()
            for i in range(91):
                if i not in usedpts:
                    imgs=G[fixed,i]; usedpts.update(map(int,imgs))
                    register(D^(1<<i),fixed[imgs==i])
        assert len(used)==math.comb(91,k)
    return out

def canon(m):
    p=pts(m)
    pc=np.zeros(91,np.int16); pc[p]=1
    lc=np.zeros_like(pc)
    def refine(c,o):
        return np.unique(np.column_stack([c,np.sort(o[nb],axis=1)]),
                         axis=0,return_inverse=True)[1].ravel()
    while True:
        pn,ln=refine(pc,lc),refine(lc,pc)
        stable=(pn.max()==pc.max() and ln.max()==lc.max())
        pc,lc=pn,ln
        if stable: break
    classes=sorted((np.array(p[pc[p]==s]) for s in set(pc[p])),key=lambda h:(len(h),pc[h[0]]))
    frames=np.zeros((1,0),np.int16)
    for k in range(4):
        for h in classes:
            f=np.column_stack([np.repeat(frames,len(h),axis=0),np.tile(h,len(frames))])
            if k==1: f=f[f[:,0]!=f[:,1]]
            if k==2: f=f[~inc[join[f[:,0],f[:,1]],f[:,2]]]
            if k==3:
                a,b,c,d=f.T
                f=f[~(inc[join[a,b],d]|inc[join[b,c],d]|inc[join[c,a],d])]
            if len(f):
                frames=f
                break
        else: raise AssertionError("no extending frame")
    best=None; nbest=0; labels=None
    for start in range(0,len(frames),256):
        a,b,c,d=np.moveaxis(P[frames[start:start+256]],1,0)
        dual=np.stack([cross(b,c),cross(c,a),cross(a,b)],axis=1)
        scales=dot(d[:,None,:],dual)
        assert np.all(scales!=0)
        coords=mul[dot(P[p][None,:,None,:],dual[:,None,:,:]),inv[scales][:,None,:]]
        for u in (coords,fr[coords]):
            image=idx[enc(u)]
            assert np.all(image>=0)
            word=np.sort(image,axis=1).astype(np.uint8)
            row=word[np.lexsort(word.T[::-1])[0]]
            key=row.tobytes()
            if best is not None and key>best: continue
            chosen=image[np.all(word==row,axis=1)]
            if key!=best:
                best=key; labels=chosen.min(axis=0); nbest=len(chosen)
            else:
                labels=np.minimum(labels,chosen.min(axis=0)); nbest+=len(chosen)
    return best,nbest,labels

order=2*(9**3-1)*(9**3-9)*(9**3-81)//8
allrecs={}
for kind in ("B","C"):
    raw=cases(kind)
    assert (len(raw),sum(map(len,raw.values())))==((96,1324) if kind=="B" else (408,7914))
    records={}
    for m,marks in raw.items():
        key,stab,labels=canon(m)
        assert order%stab==0
        assert set(labels[np.searchsorted(pts(m),marks)])==set(labels)
        orbits,muls=np.unique(labels,return_counts=True)
        assert all(stab%int(n)==0 for n in muls)
        entry=(stab,tuple(map(int,orbits)),len(labels))
        assert records.setdefault(key,entry)==entry
        assert allrecs.setdefault(key,entry)==entry
    print(kind,"distinct semilinear orbits",len(records),"marked orbits",
          sum(len(v[1]) for v in records.values()),"labelled D",sum(order//v[0] for v in records.values()),
          "labelled (D,spread line)",sum((order//v[0])*v[2] for v in records.values()),flush=True)
print("union D and marked orbits",len(allrecs),sum(len(v[1]) for v in allrecs.values()))
print("D orbits by cardinality",sorted(Counter(v[2] for v in allrecs.values()).items()))
```
