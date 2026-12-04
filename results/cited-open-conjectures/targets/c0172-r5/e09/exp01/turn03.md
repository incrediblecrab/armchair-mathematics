```python
import os, sys, pickle, time
from collections import Counter
work="/tmp/seamtrace-0i5lp2cr"
sys.path.insert(0,work)
from engine import *

extra=r'''
import pickle, os
from collections import Counter
from engine import *

def load(work,name):
    with open(os.path.join(work,name),"rb") as f: return pickle.load(f)

def save(work,name,obj):
    with open(os.path.join(work,name),"wb") as f: pickle.dump(obj,f,protocol=5)

def chords(D,k):
    return sum(1<<(a*k+b) for a,b in {(min(u,v),max(u,v)) for f in D
                for u,v in combinations(f,2) if max(u,v)<k and abs(v-u)>1})

def minsets(S):
    out=[]
    for s in sorted(set(S),key=lambda x:(x.bit_count(),x)):
        if not any(x&s==x for x in out): out.append(s)
    return out

def closures(D,k,n):
    # Exact multiplicities. With the same covered off-seam vertices, marking
    # every face avoiding the uncovered vertices gives the hardest marking.
    allv=(1<<(n-k))-1
    facebits=[sum(1<<(v-k) for v in f if v>=k) for f in D]
    hist={0:1}
    for b in facebits:
        h=hist.copy()
        for c,m in hist.items(): h[c|b]=h.get(c|b,0)+m
        hist=h
    for c,count in hist.items():
        M=sum(1<<j for j,b in enumerate(facebits) if not b&(allv^c))
        assert c==__import__("functools").reduce(int.__or__,
                    (b for j,b in enumerate(facebits) if M>>j&1),0)
        yield M,count
'''
with open(os.path.join(work,"extra.py"),"w") as f: f.write(extra)
from extra import *
for k in range(4,9):
    t=time.monotonic()
    K=load(work,f"K{k}.p")
    catalog={}
    census=[]
    for off in range((3 if k<=6 else 2)+1):
        U=Universe(K,k+off)
        for i in range(off+1):
            b=k+off-i
            ds=disks(b,i)
            for D in ds:
                a=U.ones
                for f in D: a &= U.tri(f)
                cap=U.project(a)
                assert cap
                catalog.setdefault((cap,chords(D,k)),(b,i,D))
            census.append((b,i,len(ds)))
    sig={c for c,d in catalog}
    assert all(K.prune(c)==c for c in sig)
    mins=minsets(sig)
    save(work,f"cap{k}.p",(catalog,mins,census))
    # A planar auxiliary cap C disjoint from the survivor excludes EVERY
    # actual cap B: C and B glued on P have a proper four-coloring by 4CT,
    # even if duplicate chords are merged. Thus their traces intersect.
    wheel=tuple((j,(j+1)%k,k) for j in range(k))
    A=Side(wheel,Universe(K,k+1))
    wheelstats=Counter()
    for M in range(1<<k):
        r=A.rejected(M)
        h=K.prune(r)
        if not h: key="empty"
        elif any(not (s&h) for s in mins): key="auxiliary cap excludes all B"
        elif any(c&h==c and not (d&chords(wheel,k)) for c,d in catalog): key="hit"
        else: key="open"
        wheelstats[key]+=1
    print("k",k,"rooted cap cores (b,i,count)",census,"distinct (trace,chords)",len(catalog),
          "trace sets",len(sig),"minimal",len(mins),"wheel markings",dict(wheelstats),
          "seconds",round(time.monotonic()-t,2),flush=True)
    disks.cache_clear()
```
