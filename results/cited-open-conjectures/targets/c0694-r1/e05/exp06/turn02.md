```python
from itertools import combinations
from functools import lru_cache
from math import factorial, prod
import numpy as np

Z = [(7,3,2,1,1,1,1),(7,2,2,2,2,1),(6,5,1,1,1,1,1),
     (6,4,2,2,1,1),(6,3,3,2,2),(5,5,3,1,1,1),(4,4,4,4)]
def parts(n,k):
    if not n:
        yield ()
    for i in range(min(n,k),0,-1):
        for t in parts(n-i,i):
            yield (i,)+t
def safe(a):
    return not any(all(sum(z[:i])>=sum(a[:i]) for i in range(1,len(a)+1)) for z in Z)
A = [a for a in parts(16,16) if safe(a)]
assert len(A)==115
def vp(x,p):
    k=0
    while x%p==0:
        k+=1
        x//=p
    return k

def sylow(p):
    if p==2:
        for i in range(2,4):
            for j in range(4,8):
                for k in range(8,16):
                    for h in range(16):
                        yield tuple(h^(x&1)^(i if x&2 else 0)^(j if x&4 else 0)^(k if x&8 else 0) for x in range(16))
    else:
        rot=((0,1,2,3),(0,2,3,1),(0,3,1,2))
        for a in rot:
            for b in rot:
                yield tuple(a[x&3]+4*b[x>>2] for x in range(16))

@lru_cache(None)
def subs(mask,k):
    pts=[1<<i for i in range(16) if mask>>i&1]
    return tuple(map(sum,combinations(pts,k)))

for p in (3,2):
    P=list(sylow(p))
    assert len(set(P))==p**vp(322560,p)
    lut=np.zeros((2,256,len(P)),dtype=np.uint16)
    for side in range(2):
        bits=np.array([[1<<g[i+8*side] for g in P] for i in range(8)],dtype=np.uint16)
        for mask in range(1,256):
            b=mask&-mask
            lut[side,mask]=lut[side,mask-b]|bits[b.bit_length()-1]
    def match(rem,sizes,K,lim):
        if len(sizes)<=1:
            return (rem,),K
        k=sizes[0]
        seen=set()
        for u in subs(rem,k):
            if u in seen: continue
            images=lut[0,u&255,K]|lut[1,u>>8,K]
            seen.update(map(int,np.unique(images)))
            stab=K[images==u]
            if len(stab)<lim: continue
            hit=match(rem^u,sizes[1:],stab,lim)
            if hit is not None:
                blocks,group=hit
                return (u,)+blocks,group
        return None
    tested=0
    for a in sorted(A,key=lambda a:(prod(factorial(i) for i in a),a)):
        B=prod(factorial(i) for i in a)
        lim=p**max(0,1+vp(B,p)-vp(240,p))
        if lim>len(P): continue
        tested+=1
        hit=match(65535,tuple(sorted(a)),np.arange(len(P),dtype=np.int32),lim)
        if hit is not None:
            blocks,K=hit
            blocks=[tuple(i for i in range(16) if u>>i&1) for u in blocks]
            print("OBSTRUCTION",p,a,"blocks",blocks,"stabilizing p-subgroup",len(K),
                  "Young order",B,"valuation of required denominator",vp(240*len(K),p),
                  "valuation of numerator",vp(B,p),flush=True)
            assert all({P[g][x] for x in b}==set(b) for b in blocks for g in K)
            assert B%(240*len(K))
            break
    else:
        print("No Sylow orbit divisibility obstruction at",p,"eligible safe shapes",tested,flush=True)
```
