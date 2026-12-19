```python
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np
from sympy import primerange

N = 8223
m = 4112
intervals = [(78,83),(85,85),(185,190),(231,243),(323,323),(325,325),
 (407,413),(415,415),(435,446),(448,448),(555,557),(585,587),(747,747),
 (773,774),(791,791),(813,813),(831,838),(855,856),(941,952),(954,954),
 (1047,1049),(1073,1079),(1121,1126),(1277,1291),(1325,1325),(1367,1367),
 (1401,1404),(1445,1445),(1463,1469),(1587,1587),(1589,1589),(1625,1625),
 (1627,1627),(1677,1679),(1703,1715),(1718,1718),(1755,1755),(1775,1779),
 (1782,1782),(1803,1809),(1978,1978),(2027,2035),(2195,2196),(2217,2220),
 (2243,2255),(2301,2305),(2327,2327),(2445,2458),(2487,2489),(2601,2617),
 (2667,2677),(2723,2724),(2727,2727),(2963,2966),(3077,3088)]
targets = [i for a,b in intervals for i in range(a,b+1)]
assert len(targets) == 262

def signed(n,k):
    a = [1]
    for i in range(1,k):
        a.append(-a[-1]*(n+1-i)//i)
    return a

B = signed(N,m)
H = [0]+[-x for x in signed(N-2,m-1)]
assert all(x % 4111 == 4110 for x in H[1:])
def luc(n,p):
    z,u = 1,1
    while n:
        n,d = divmod(n,p)
        if d:
            z *= ((1 << (u*(d+1)))-1)//((1 << u)-1)
        u *= p
    return z

primes = list(map(int,primerange(2,N+1)))
glob = (1<<4073)-(1<<78)
supports = {p:(luc(N,p)|(luc(N-2,p)<<1)) & glob for p in primes}

def ii(a):
    while a:
        b = a & -a
        yield b.bit_length()-1
        a ^= b

def keys(p,I,sign=1,shift=(0,0)):
    b = np.array([shift[0]],dtype=np.int32)
    h = np.array([shift[1]],dtype=np.int32)
    for i in I:
        x,y = sign*(B[i]%p),sign*(H[i]%p)
        b = np.concatenate((b-x,b,b+x))
        h = np.concatenate((h-y,h,h+y))
    return (b%p)*p + h%p

@lru_cache(maxsize=32)
def allowed(p,I):
    return np.unique(keys(p,I))

def base(p,J):
    # Homogeneous necessary equations allow the sign normalization a_t=+1.
    t,*I = J
    k = len(I)//2
    l = keys(p,I[:k],1,(B[t]%p,H[t]%p))
    r = keys(p,I[k:],-1)
    order = np.argsort(r)
    sr = r[order]
    lo = np.searchsorted(sr,l,'left')
    hi = np.searchsorted(sr,l,'right')
    num = hi-lo
    n = int(num.sum())
    if n > 160000:
        return None,n
    u = np.repeat(np.arange(len(l),dtype=np.int32),num)
    start = np.repeat(np.cumsum(num)-num,num)
    v = order[lo[u] + np.arange(n)-start]
    D = {t:np.ones(n,dtype=np.int8)}
    for side,w in ((I[:k],u),(I[k:],v)):
        for i in side:
            D[i] = (w%3-1).astype(np.int8)
            w = w//3
    return D,n

def partial(q,known,D,n):
    b = np.zeros(n,dtype=np.int32)
    h = b.copy()
    for i in known:
        v = D[i].astype(np.int32)
        b -= (B[i]%q)*v
        h -= (H[i]%q)*v
    return (b%q)*q+h%q

def runs(S):
    out=[]
    for i in sorted(S):
        if out and out[-1][1]+1==i:
            out[-1]=(out[-1][0],i)
        else:
            out.append((i,i))
    return out

# Test the cheapest branches first. For each root row every survivor retains
# a simultaneous assignment to its columns; outside columns are never set to zero.
plans=[]
for t in targets:
    f=(1<<4073)-(1<<t)
    roots=[]
    for p,s in supports.items():
        a=s & f
        if not (a>>t)&1:
            continue
        d=a.bit_count()
        if d<=26:
            roots.append((d,-p,a))
    roots.sort()
    plans.append((roots[0][0] if roots else 100,t,roots))

remain=set(targets)
stats=Counter()
stages=Counter()
examples=[]
start=monotonic()
for cost,t,roots in sorted(plans):
    if monotonic()-start > 255:
        break
    stats["processed"]+=1
    f=(1<<4073)-(1<<t)
    tried=0
    for d,negp,a in roots:
        p=-negp
        if tried>=3 or monotonic()-start>255:
            break
        if 3**(d-1)>240000*p*p and d>16:
            continue
        J=list(ii(a))
        D,n=base(p,J)
        if D is None:
            continue
        tried+=1
        stats["root tables"]+=1
        n0=n
        if n:
            checks=[]
            for q,s in supports.items():
                v=s&f
                if q==p or not (v&a):
                    continue
                ext=v&~a
                e=ext.bit_count()
                if e<=13:
                    checks.append((3**e/(q*q),e,-q,v&a,ext))
            for _,e,negq,common,ext in sorted(checks):
                q=-negq
                need=partial(q,ii(common),D,n)
                vals=allowed(q,tuple(ii(ext)))
                ind=np.searchsorted(vals,need)
                keep=vals[np.minimum(ind,len(vals)-1)]==need
                n=int(keep.sum())
                if not n:
                    break
                if n<len(keep):
                    D={i:w[keep] for i,w in D.items()}
        if not n:
            remain.remove(t)
            stages["root" if not n0 else "joined"]+=1
            if len(examples)<15:
                examples.append((t,p,d,n0,None if not n0 else q))
            break
        stats["nonempty projections"]+=1
print("processed",dict(stats),"exclusions",dict(stages),"seconds",round(monotonic()-start,1))
print("sample certificates (t,root,trits,root survivors,rejecting join)",examples)
print("remaining first indices",len(remain),runs(remain))
print("Untested first indices are included in remaining. No modular word is a profile.")
```
