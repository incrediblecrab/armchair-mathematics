```python
from pathlib import Path
from tempfile import mkdtemp
import sys

work = Path(mkdtemp(prefix="ktt8_"))
print("WORK", work, flush=True)
(work / "ktt.py").write_text(r'''
from itertools import combinations
from functools import cache
import numpy as np

def pad(p, n):
    return tuple(p) + (0,) * (n-len(p))

@cache
def parts(s, n, top):
    if s == 0:
        return ((),)
    if n == 0 or s > n*top:
        return ()
    return tuple((a,)+q for a in range(min(s,top), (s+n-1)//n-1, -1)
                 for q in parts(s-a,n-1,a))

def lr(l, m, v, cap=None):
    """Count lattice reading words of SSYT of v/l with content m; cap=None is exhaustive."""
    while m and m[-1] == 0:
        m = m[:-1]
    n = len(v)
    if len(l)>n and any(l[n:]) or len(m)>n:
        return 0
    l = pad(l[:n],n)
    if sum(l)+sum(m)!=sum(v) or any(x>y for x,y in zip(l,v)) or any(x>y for x,y in zip(m,v)):
        return 0
    if not m:
        return int(l==tuple(v))
    k=len(m)
    zeros=(0,)*k
    def rows(i,used,above,limit):
        if i==n:
            return 1
        length=v[i]-l[i]
        if i==n-1:
            a=tuple(y-x for x,y in zip(used,m))
            if any(a[j]>used[j-1]-used[j] for j in range(1,k)):
                return 0
            if i:
                up=l[i-1]
                pos=l[i]
                for j in range(k):
                    pos+=a[j]
                    if pos>up:
                        return 0
                    up+=above[j]
            return 1
        count=0
        t=min(k,i+1)
        a=[0]*k
        bounds=[min(m[j]-used[j], used[j-1]-used[j]) if j else m[0]-used[0] for j in range(t)]
        tail=[0]*(t+1)
        for j in range(t-1,-1,-1):
            tail[j]=tail[j+1]+bounds[j]
        def fill(j,left,up):
            nonlocal count
            if j==t:
                if not left:
                    count+=rows(i+1,tuple(x+y for x,y in zip(used,a)),tuple(a),
                                None if limit is None else limit-count)
                return
            hi=min(bounds[j],left)
            if i:
                hi=min(hi,up-(v[i]-left))
            lo=max(0,left-tail[j+1])
            for z in range(lo,hi+1):
                a[j]=z
                fill(j+1,left-z,up+above[j])
                if limit is not None and count>=limit:
                    break
            a[j]=0
        fill(0,length,l[i-1] if i else 0)
        return count
    return rows(0,zeros,zeros,cap)

def horn(n):
    rows=[]
    for r in range(1,n):
        bysize={}
        for I in combinations(range(n),r):
            p=tuple(i-j for j,i in reversed(tuple(enumerate(I))))
            bysize.setdefault(sum(p),[]).append((I,p))
        for a,L in bysize.items():
            for b,R in bysize.items():
                for I,p in L:
                    for J,q in R:
                        for K,t in bysize.get(a+b,()):
                            if lr(p,q,t,2)==1:
                                h=[0]*(3*n)
                                for i,j,k in zip(I,J,K):
                                    h[i]=h[n+j]=1
                                    h[2*n+k]=-1
                                rows.append(h)
    return np.array(rows,dtype=np.int16)

def gaps(p):
    return tuple(x-y for x,y in zip(p,p[1:]))

def residual(b,g):
    d=tuple(tuple(x-y for x,y in zip(p,q)) for p,q in zip(b,g))
    if any(p[-1]<0 or any(x<y for x,y in zip(p,p[1:])) for p in d):
        return None
    return d

def dominates(b,g):
    d=residual(b,g)
    return d is not None and lr(*d,cap=1)==1
''')
sys.path.insert(0,str(work))
from ktt import *
from collections import Counter
import pickle

assert lr((2,1),(2,1),(3,2,1))==2
for n in (6,7,8):
    H=horn(n)
    print("coefficient-one Horn rows",n,len(H),flush=True)
    if n<8:
        assert len(H)=={6:521,7:2042}[n]
np.save(work/"H.npy",H)

N=8
P=[[pad(p,N) for p in parts(s,N,s)] for s in range(13)]
minimal=[]
hits=Counter()
for s in range(13):
    fresh=[]
    for u in range(s//2+1):
        for l in P[u]:
            if l[-1]: continue
            for m in P[s-u]:
                if m[-1] or (2*u==s and l>m): continue
                for v in P[s]:
                    b=(l,m,v)
                    if lr(*b,cap=4)!=4: continue
                    hits[s]+=1
                    if not any(dominates(b,g) for g in minimal):
                        fresh.append(b)
                        if l!=m:
                            fresh.append((m,l,v))
    minimal.extend(fresh)
    if fresh or hits[s]:
        print("size",s,"hits up to swap",hits[s],"new oriented cuts",len(fresh),flush=True)
with (work/"seeds.pkl").open("wb") as f:
    pickle.dump(minimal,f)
print("library by padded rank",dict(sorted(Counter(sum(x>0 for x in g[2]) for g in minimal).items())))
if minimal:
    g=minimal[0]
    print("first cut",g,"exact unit count",lr(*g),"Horn slack range",
          (int((H@np.array(sum(g,()))).min()),int((H@np.array(sum(g,()))).max())))
```
