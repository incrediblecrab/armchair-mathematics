```python
from pathlib import Path
src = r'''
import hashlib, json, time
from collections import Counter
import numpy as np
from mixed_manna_joint5_v2 import alphabet, digits, canonical, cases

def advance(f, col):
    v=np.asarray(col,dtype=np.int64)
    states=[]
    for k in range(4):
        z=v.copy(); z[k]*=-3
        h=v.copy(); h[k]*=-1
        d=f[:,::2]+z
        q=np.minimum(f[:,1::2]+z,d-4*np.maximum(h,0))
        keep=(q<=0).all(axis=1)
        if keep.any():
            a=np.empty((int(keep.sum()),8),dtype=np.int64)
            a[:,::2]=d[keep]; a[:,1::2]=q[keep]
            states.append(a)
    if not states:return np.empty((0,8),dtype=np.int64)
    a=np.unique(np.concatenate(states),axis=0)
    return a[((a[:,None,:]<=a[None,:,:]).all(axis=2).sum(axis=0)==1)]

def build(limit=210):
    # A fully labeled ordinary closure: no pool greedy assumption and no
    # identification of D=0,R=0 with D=0,R=1 before an arbitrary suffix.
    start=time.monotonic()
    words=[""]; fronts=[np.zeros((1,8),dtype=np.int64)]
    mins=np.zeros((1,8),dtype=np.int64)
    edge_count=witness_count=pos=0
    digest=hashlib.sha256()
    while pos<len(words) and time.monotonic()-start<limit:
        for j,c in enumerate(alphabet):
            a=advance(fronts[pos],c)
            assert len(a),(words[pos],j)
            possible=np.flatnonzero((a.min(axis=0)<=mins).all(axis=1))
            for ix in possible:
                cover=(a[:,None,:]<=fronts[ix][None,:,:]).all(axis=2)
                if cover.any(axis=0).all():break
            else:
                ix=len(words)
                words.append(words[pos]+digits[j]); fronts.append(a)
                mins=np.vstack((mins,a.min(axis=0)))
                cover=np.eye(len(a),dtype=bool)
            # Each retained reference state has a reachable labeled witness
            # no worse in BOTH D and Q, a continuation-preserving order.
            witness=np.argmax(cover,axis=0)
            assert (a[witness]<=fronts[ix]).all()
            digest.update(np.array([pos,j,ix,len(witness),*witness],dtype="<u4").tobytes())
            edge_count+=1;witness_count+=len(witness)
        pos+=1
        if pos%500==0:
            print("closure progress",pos,len(words),round(time.monotonic()-start,1),flush=True)
    return words,fronts,pos,edge_count,witness_count,digest.hexdigest()
'''
p=Path("mixed_manna_joint5_closure_v3.py")
if p.exists(): assert p.read_text()==src
else:
    with p.open("x") as f:f.write(src)
exec(compile(src,str(p),"exec"))
from itertools import product
words,fs,pos,ne,nw,digest=build()
print("full-label ordinary closure: references, expanded, edges, witnesses, states, digest:",
      len(words),pos,ne,nw,sum(map(len,fs)),digest,flush=True)
print("depths",sorted(Counter(map(len,words)).items()),"largest frontier",max(map(len,fs)),flush=True)
classes={}
for w in words: classes.setdefault(canonical(w),[]).append(w)
print("distinct prefixes up to positive row scaling, row permutations and first-two swap:",
      len(classes),"all five-sign queries:",32*len(classes),
      "already excluded:",sum(r in classes for r,s in cases()),flush=True)
print("nonempty longest references", sorted(words,key=lambda w:(-len(w),w))[:20],flush=True)
if pos==len(words):
    data=json.dumps(dict(words=words,edges=ne,witnesses=nw,digest=digest))
    p=Path("mixed_manna_joint5_refwords_v3.json")
    if p.exists(): assert p.read_text()==data
    else:
        with p.open("x") as f:f.write(data)
```
