```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="g35_fibers_"))
code = r'''
from functools import lru_cache
from itertools import product
from math import prod
from collections import Counter
import numpy as np
import time

P = 65537
r = (0,0,0,1,2)

@lru_cache(None)
def comp(d,n):
    if n == 1:
        return ((d,),) if d >= 0 else ()
    return tuple((i,)+t for i in range(d+1) for t in comp(d-i,n-1))

def bounded(d,w):
    if len(w) == 1:
        if 0 <= d <= w[0]:
            yield (d,)
        return
    for i in range(max(0,d-sum(w[1:])),min(d,w[0])+1):
        for v in bounded(d-i,w[1:]):
            yield (i,)+v

def inc(v,j,d):
    return v[:j]+(v[j]+d,)+v[j+1:]

class Problem:
    def __init__(self,x,b):
        self.x,self.b = x,b
        K = (x+b-sum(r))//3
        assert x+b == sum(r)+3*K
        def weight(k):
            return tuple(t+3*i for t,i in zip(r,k))
        self.src = sorted((u,k) for k in comp(K,5) for u in bounded(b,weight(k)))
        idx = {c:i for i,c in enumerate(self.src)}
        pure,mixed = [],[]
        for s in range(1,K+1):
            for h in range(max(0,3*s-x),min(b,3*s)+1):
                for a in comp(K-s,5):
                    w = weight(a)
                    for v in bounded(b-h,w):
                        cs = tuple(idx[(inc(v,j,h),inc(a,j,s))] for j in range(5))
                        rec = ((s,h,a,v),cs,w)
                        (pure if h==0 else mixed).append(rec)
        pure.sort(key=lambda t:(t[0][3],t[0][0],t[0][2]))
        self.labels,self.cols,self.slopes = map(tuple,zip(*(pure+mixed)))
        self.np = len(pure)

def echelon(rows,n):
    buckets = [[] for _ in range(n)]
    for i,d in rows:
        if d:
            buckets[min(d)].append((i,d))
    piv = {}
    det = 1
    for c,L in enumerate(buckets):
        if not L:
            continue
        z = min(range(len(L)),key=lambda j:len(L[j][1]))
        i,d = L.pop(z)
        a = d.pop(c)
        det = det*a%P
        ai = pow(a,-1,P)
        tail = {k:v*ai%P for k,v in d.items()}
        piv[c] = (i,tail)
        for ii,e in L:
            b = e.pop(c)
            for k,v in tail.items():
                w = (e.get(k,0)-b*v)%P
                if w:
                    e[k]=w
                else:
                    e.pop(k,None)
            if e:
                buckets[min(e)].append((ii,e))
        L.clear()
    return piv,det

def screen(M,q):
    start=time.monotonic()
    n=len(M.src)
    def row(i):
        return {c:(1+q*w)%P for c,w in zip(M.cols[i],M.slopes[i]) if (1+q*w)%P}
    pure,d0=echelon(((i,row(i)) for i in range(M.np)),n)
    E=[None]*n
    for j in reversed(range(n)):
        if j not in pure:
            E[j]={j:1}
        else:
            d={}
            for k,v in pure[j][1].items():
                for l,t in E[k].items():
                    d[l]=d.get(l,0)-v*t
            E[j]={l:t%P for l,t in d.items() if t%P}
    def mixed():
        for i in range(M.np,len(M.cols)):
            d={}
            for c,w in zip(M.cols[i],M.slopes[i]):
                v=1+q*w
                for l,t in E[c].items():
                    d[l]=d.get(l,0)+v*t
            yield i,{l:t%P for l,t in d.items() if t%P}
    mix,d1=echelon(mixed(),n)
    I=[i for i,t in pure.values()]+[i for i,t in mix.values()]
    J=list(pure)+list(mix)
    print("q, pure rank, surviving coordinates, mixed rank, full rank, nullity, ordered pivot determinant mod 65537, seconds:",
          q,len(pure),n-len(pure),len(mix),len(J),n-len(J),d0*d1%P,round(time.monotonic()-start,2),flush=True)
    return I,J
'''
(work/"fibers.py").write_text(code)
print("work:",work,flush=True)
exec(code)
M=Problem(8,7)
print("(8,7): columns, pure rows, mixed rows, fibers:",len(M.src),M.np,len(M.cols)-M.np,len(set(u for u,k in M.src)),flush=True)
for q in (0,1):
    I,J=screen(M,q)
    np.savez(work/f"piv_8_7_{q}.npz",I=I,J=J)
```
