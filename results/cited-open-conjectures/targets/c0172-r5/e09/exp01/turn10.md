```python
from functools import lru_cache, reduce
from itertools import combinations
from operator import or_
from collections import Counter
import numpy as np, time

# Test an unbounded-size extension of the seam search: substitute triangulated
# disks for faces of A. If a filling realizes a rainbow port with all three
# port corners already satisfied, it dominates a marked face, even on P.
start=time.monotonic()
@lru_cache(None)
def disks(b,i):
    if b==2: return ((),) if not i else ()
    out=[]
    for j in range(1,b-1):
        for h in range(i+1):
            for A in disks(j+1,h):
                a=tuple(tuple(v if v<=j else b+v-j-1 for v in f) for f in A)
                for B in disks(b-j,i-h):
                    z=tuple(tuple(v+j if v<b-j else b+h+v-(b-j) for v in f) for f in B)
                    out.append(((0,j,b-1),)+a+z)
    if i: out.extend(((0,b-1,b),)+D for D in disks(b+1,i-1) if not any(0 in f and b-1 in f for f in D))
    return tuple(out)

def prime(D,n):
    F={tuple(sorted(f)) for f in D}|{(0,1,2)}
    adj=[set() for _ in range(n)]
    for f in F:
        for a,b in combinations(f,2): adj[a].add(b); adj[b].add(a)
    for a in range(n):
        for b in adj[a]:
            if b>a and any(c>b and (a,b,c) not in F for c in adj[a]&adj[b]): return False
    return True

def pack(v): return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
def bits(x):
    while x:
        a=x&-x; x-=a
        yield a.bit_length()-1
def run(i):
    n=i+3; base=4**i; ones=(1<<base)-1
    C=[np.full(base,j,np.uint8) for j in range(3)]+[(np.arange(base)//4**j%4).astype(np.uint8) for j in range(i)]
    @lru_cache(None)
    def tri(f):
        a,b,c=f
        return pack((C[a]!=C[b])&(C[b]!=C[c])&(C[c]!=C[a]))
    @lru_cache(None)
    def good(vs):
        assert len(vs)>=3
        return reduce(or_,(tri(f) for f in combinations(vs,3)),0)
    cores=pr=total=closures=fails=exactfail=0; ex=None
    for D in disks(3,i):
        cores+=1
        if not prime(D,n): continue
        pr+=1
        ff=[tuple(sorted(f)) for f in D]
        fb=[sum(1<<v for v in f) for f in ff]
        goods=[good(tuple(sorted({w for f in ff if v in f for w in f if w!=v}))) for v in range(n)]
        rain=[tri(f) for f in ff]
        cov={0}
        for b in fb: cov.update({c|b for c in cov})
        total+=1<<len(D); closures+=len(cov)
        badcov=[]
        for c in cov:
            w=ones
            for z in bits(((1<<n)-1)^c): w&=goods[z]
            for z,b in enumerate(fb):
                if not b&~c: w&=rain[z]
            if not w:
                fails+=1; badcov.append(c)
                if ex is None: ex=(D,sum(1<<z for z,b in enumerate(fb) if not b&~c),c)
        if badcov:
            # Failed hardest markings do not imply failure of the other
            # markings in their closure. Count them separately and exactly.
            badcov=set(badcov)
            cc=[0]; ww=[ones]
            for b,x in zip(fb,rain):
                cc += [u|b for u in cc]; ww += [u&x for u in ww]
            for c,w in zip(cc,ww):
                if c in badcov:
                    for z in bits(((1<<n)-1)^c): w&=goods[z]
                    exactfail+=not w
    print("port filling interior vertices, rooted disks, separator-free, markings, hardest markings,"
          " failed hardest, exact failed markings, first failure (faces, marking mask, covered vertices), sec:",
          i,cores,pr,total,closures,fails,exactfail,ex,round(time.monotonic()-start,2),flush=True)
for i in range(1,8): run(i)
```
