```python
from pathlib import Path
import json
work = Path("/tmp/degree8256_3ukfi__w")
src = r'''
from math import comb
from collections import defaultdict, Counter
import numpy as np
from start import subsets, key, hits

def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def scatter(x,ks):
    return sum(1 << ks[i] for i in indices(x))

def prime_rows(n,p,a):
    N = max(n-3,a*p)
    if N > n:
        return {}
    r = N-a*p
    assert 0 <= r < p
    v = defaultdict(lambda:[0]*4)
    for t in range(n-N+1):
        for j in range(a+1):
            c = (-1)**(a-j)*comb(a,j)
            for i in range(r+1):
                v[t+j*p+i][t] += c*(-1)**(r-i)*comb(r,i)
    return {k:tuple(x%p for x in z) for k,z in v.items() if any(x%p for x in z)}

def dyad_rows(n,m):
    s = n-3-8192
    v = defaultdict(lambda:[0]*4)
    for j in range(0,8193,8192//(m//2)):
        c = comb(8192,j)%m
        for t in range(4):
            for i in range(s+1):
                v[t+j+i][t] += c*(-1)**(s-i)*comb(s,i)
    return {k:tuple(x%m for x in z) for k,z in v.items() if any(x%m for x in z)}

def join(mask, states, rows, p, limit=40, statecap=25000):
    ks = sorted(rows)
    free = [k for k in ks if not (mask>>k)&1]
    if len(free)>limit:
        return None
    known = [k for k in ks if (mask>>k)&1]
    old = defaultdict(list)
    for z in states:
        v = [0]*4
        for k in known:
            if (z>>k)&1:
                for t in range(4):
                    v[t] -= rows[k][t]
        old[tuple(x%p for x in v)].append(z)
    def tab(seg):
        return subsets(np.array([rows[k] for k in seg],dtype=np.int64),p)
    a = len(free)//2
    L,R = free[:a],free[a:]
    X,Y = tab(L),tab(R)
    order = np.argsort(key(Y,p))
    sk = key(Y,p)[order]
    out=[]
    for target, zs in old.items():
        wanted=key((np.array(target,dtype=np.int64)-X)%p,p)
        lo=sk.searchsorted(wanted)
        count=sk.searchsorted(wanted,side="right")-lo
        sz=int(count.sum())
        if len(out)+sz*len(zs)>statecap:
            return None
        i=np.repeat(np.arange(len(lo)),count)
        j=order[lo[i]+np.arange(len(i))-np.repeat(np.cumsum(count)-count,count)]
        for x,y in zip(i,j):
            extra=scatter(int(x),L)|scatter(int(y),R)
            out.extend(z|extra for z in zs)
    assert 0 in out
    return mask|sum(1<<k for k in free),out

def mid(n,mask,z):
    k=n//2
    bit=(z>>k)&1
    while k>=0 and all(((mask>>i)&1) and ((z>>i)&1)==bit for i in (k,n-k)):
        k-=1
    return k+1,bit

def seed(n):
    w,lr=json.loads((work/f"seed{n}.json").read_text())
    sides=list(range(w))+list(range(n,n-w,-1))
    return sum(1<<k for k in sides),[l|scatter(r,sides[w:]) for l,r in lr]
'''
(work/"join.py").write_text(src)
import sys
sys.path.insert(0,str(work))
exec(src)
import pickle
from sympy import primerange
for n in range(8256,8262):
    mask,states=seed(n)
    for p,a in [(8191,1),(4129,2),(4127,2),(4111,2),(4099,2)]:
        rows=prime_rows(n,p,a)
        if not rows: continue
        fresh=sum(not ((mask>>k)&1) for k in rows)
        result=join(mask,states,rows,p)
        print(n,p,"new",fresh,"states",None if result is None else len(result[1]),flush=True)
        if result is not None: mask,states=result
    (work/f"base{n}").write_bytes(pickle.dumps((mask,states)))
    for m in (4,8):
        rows=dyad_rows(n,m)
        free=[k for k in sorted(rows) if not ((mask>>k)&1)]
        print(n,"mod",m,"new",len(free),"central new",[k for k in free if 3500<k<4800],flush=True)
        result=join(mask,states,rows,m,limit=20)
        if result is not None:
            mask,states=result
            print("  joined",len(states),"central (first index,value):",dict(Counter(mid(n,mask,z) for z in states)),flush=True)
    (work/f"dy{n}").write_bytes(pickle.dumps((mask,states)))
```
