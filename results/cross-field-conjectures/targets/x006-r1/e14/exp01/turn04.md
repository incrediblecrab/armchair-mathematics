```python
from itertools import product
from collections import Counter
from math import gcd, comb
import hashlib, time
import numpy as np

# Self-contained: the runner does not preserve modules between turns.
start = time.monotonic()
abc = [(s*x,s*y,s,s) for s in (1,-1) for x in (0,1,2,5) for y in (0,1,2,5)]
digits = "0123456789ABCDEFGHIJKLMNOPQRSTUV"
def advance(f, col):
    v = np.array(col, dtype=np.int64)
    children = []
    for k in range(4):
        z = v.copy(); z[k] *= -3
        h = v.copy(); h[k] *= -1
        d = f[:,::2] + z
        q = np.minimum(f[:,1::2] + z, d - 4*np.maximum(h,0))
        ok = (q<=0).all(axis=1)
        if ok.any():
            a = np.empty((int(ok.sum()),8), dtype=np.int64)
            a[:,::2], a[:,1::2] = d[ok], q[ok]
            children.append(a)
    if not children:
        return np.empty((0,8),dtype=np.int64)
    a = np.unique(np.concatenate(children),axis=0)
    return a[((a[:,None,:]<=a[None,:,:]).all(axis=2).sum(axis=0)==1)]

# An edge covers target T exactly when each labeled state of T has a
# reachable source child no worse in both D and Q for every agent.
words=[""]; fronts=[np.zeros((1,8),dtype=np.int64)]
mins=fronts[0].copy()
pos=edges=witnesses=0
sha=hashlib.sha256()
while pos<len(words) and time.monotonic()-start<225:
    for j,c in enumerate(abc):
        a=advance(fronts[pos],c)
        assert len(a),(words[pos],j)
        for ix in np.flatnonzero((a.min(axis=0)<=mins).all(axis=1)):
            cover=(a[:,None,:]<=fronts[ix][None,:,:]).all(axis=2)
            if cover.any(axis=0).all(): break
        else:
            ix=len(words)
            words.append(words[pos]+digits[j]); fronts.append(a)
            mins=np.vstack((mins,a.min(axis=0)))
            cover=np.eye(len(a),dtype=bool)
        wit=np.argmax(cover,axis=0)
        assert (a[wit]<=fronts[ix]).all()
        sha.update(np.array([pos,j,ix,len(wit),*wit],dtype="<u4").tobytes())
        edges+=1; witnesses+=len(wit)
    pos+=1
    if pos%500==0:
        print("progress",pos,len(words),round(time.monotonic()-start,1),flush=True)

print("labeled closure: refs, expanded, edges, witnesses, states, SHA256:",
      len(words),pos,edges,witnesses,sum(map(len,fronts)),sha.hexdigest(),flush=True)
print("depths",sorted(Counter(map(len,words)).items()),"largest frontier",max(map(len,fronts)),flush=True)

def canonical(w):
    rows = list(zip(*(abc[digits.index(j)] for j in w))) if w else [()]*4
    def norm(rs):
        return tuple(sorted(tuple(v//(gcd(*r) or 1) for v in r) for r in rs))
    a=norm(rows)
    return min(a,norm([r[1::-1]+r[2:] for r in rows])) if len(w)>=2 else a

def comps(t):
    return [(a,b,c,t-a-b-c) for a in range(t+1)
            for b in range(t+1-a) for c in range(t+1-a-b)]
def requirements(k,G):
    a={tuple(G-g[i]+3*c[i] for i in range(4))
       for g in comps(G) for c in comps(k-G)}
    return np.array(sorted(z for z in a if max(z)<=4),dtype=np.int64).reshape(-1,4)
req={(k,G):requirements(k,G) for k in (4,5) for G in range(k+1)}
def residual(f,k):
    d=f[:,::2]; q=f[:,1::2]
    assert ((d-q)%4==0).all()
    r=(d-q)//4
    cap=np.where(r==0,4,np.minimum(4,(-q)//np.maximum(1,r)))
    return tuple(G for G in range(k+1) if not
                 (req[k,G][None,:,:]<=cap[:,None,:]).all(axis=2).any())

classes={}; count4=Counter(); count5=Counter()
for w,f in zip(words,fronts):
    r=canonical(w); b4=residual(f,4); b5=residual(f,5)
    if r in classes:
        assert (b4,b5)==classes[r][1:],w
    else:
        classes[r]=(w,b4,b5)
    for G in b4:count4[G]+=comb(4,G)
    for G in b5:count5[G]+=comb(5,G)
print("canonical classes",len(classes),"labeled residual sign counts length four/five",dict(count4),dict(count5))
print("canonical five-column queries requiring shared magnitudes:",
      sum(comb(5,G) for w,b4,b5 in classes.values() for G in b5))
# A compact catalog for the next exact solver run, grouped by the number
# of goods among the five suffix items. '_' denotes the empty reference.
for b in sorted({v[2] for v in classes.values()}):
    print("G",b,":"," ".join(w or "_" for w,_,b5 in classes.values() if b5==b))
print("elapsed",round(time.monotonic()-start,2))
```
