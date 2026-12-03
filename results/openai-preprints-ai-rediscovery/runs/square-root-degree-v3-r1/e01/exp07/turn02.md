```python
import numpy as np
from itertools import permutations
from collections import defaultdict

U = np.uint64
pc16 = np.array([i.bit_count() for i in range(65536)], dtype=np.int16)
def pc(t, k):
    return sum(pc16[(t >> U(b)) & U(65535)] for b in range(0, 1 << k, 16))
def cut(t, k, q, v):
    z = np.zeros_like(t)
    for j in range(1 << (k-1)):
        p = ((j >> q) << (q+1)) + (v << q) + (j % (1 << q))
        z |= ((t >> U(p)) & U(1)) << U(j)
    return z
def costs(t, k, prev, F, R):
    f = np.full(t.shape, 2000, dtype=np.int16)
    r = f.copy()
    stop = np.ones(t.shape, bool)
    unate = stop.copy()
    arity = np.zeros(t.shape, np.int8)
    for q in range(k):
        a,b = (cut(t,k,q,v) for v in range(2))
        arity += a != b
        unate &= ((a & ~b) == 0) | ((b & ~a) == 0)
        nz = pc(a,k-1) != pc(b,k-1)
        stop &= ~nz
        if prev is not None:
            ia, ib = np.searchsorted(prev, a), np.searchsorted(prev, b)
            assert np.all(prev[ia]==a) and np.all(prev[ib]==b)
        else:
            ia, ib = a, b
        f = np.minimum(f, F[ia] + F[ib] + (1 << k)*nz)
        r = np.minimum(r, np.where(nz, R[ia]+R[ib]+(1 << k), 2000))
    return np.where(stop,0,f), np.where(stop,0,r), unate, arity

def W(t,k,s):
    m = U(sum(1<<j for j in range(1<<k) if (s&j).bit_count()%2))
    if not s:
        return (1<<k) - 2*pc(t,k)
    return 2*(2*pc(t&m,k) - pc(t,k))
def key(t,k,d):
    a = np.zeros(len(t), dtype=np.int64)
    for s in range(1<<k):
        if s.bit_count()==d:
            w = W(t,k,s)
            # All degree <=3 Boolean functions have coefficients in (1/4)Z.
            step = 1 << (k-2)
            assert np.all(w%step==0)
            a = 9*a + w//step+4
    return a
def joins(t,keys,indices):
    ix = np.argsort(keys)
    sk = keys[ix]
    l = sk.searchsorted(keys[indices])
    r = sk.searchsorted(keys[indices],side="right")
    return np.repeat(indices,r-l), ix[np.concatenate([np.arange(i,j) for i,j in zip(l,r)])]

F=R=np.zeros(2,dtype=np.int16)
for k in range(1,5):
    t = np.arange(1 << (1<<k),dtype=U)
    F,R,_,_=costs(t,k,None,F,R)
h=t[W(t,4,15)==0]
I,J=joins(h,key(h,4,3),np.arange(len(h)))
t5=np.sort(h[I] | (h[J]<<U(16)))
F5,R5,u5,a5=costs(t5,5,None,F,R)

# Reduce the first half modulo all signed input permutations and output negation.
perms=np.array([ [sum(((j>>p[i])&1)<<i for i in range(5)) for j in range(32)]
                 for p in permutations(range(5))],dtype=U)
js=np.arange(32,dtype=U)
xp=js[:,None]^js[None,:]
seen=set()
reps=[]
weights=[]
for ix, t in enumerate(t5):
    n=int(t)
    if n in seen: continue
    orbit=np.bitwise_or.reduce(((t >> perms)&U(1))<<js,axis=1)
    orbit=np.bitwise_or.reduce(((orbit[:,None,None]>>xp)&U(1))<<js,axis=2).ravel()
    vs=set(map(int,orbit)) | set(map(int,U(0xffffffff)^orbit))
    reps.append(ix)
    weights.append(len(vs))
    seen.update(vs)
assert len(seen)==len(t5)==sum(weights)
print("five-bit orbits:",len(reps))
reps=np.array(reps)
I,J=joins(t5,key(t5,5,3),reps)
mult=np.array(weights)[np.searchsorted(reps,I)]
t6=t5[I] | (t5[J]<<U(32))
print("six-bit half-orbit representatives:",len(t6),"weighted tables:",mult.sum())

# Degree 3 iff either half has a cubic or the quadratic profiles differ.
cubic5 = np.zeros(len(t5),bool)
for s in range(32):
    if s.bit_count()==3: cubic5 |= W(t5,5,s)!=0
quad5=key(t5,5,2)
d3=cubic5[I] | cubic5[J] | (quad5[I]!=quad5[J])
F6,R6,u6,a6=costs(t6,6,t5,F5,R5)
for k,t,f,r,u,a,d,w in [(5,t5,F5,R5,u5,a5,cubic5,np.ones(len(t5),dtype=int)),
                           (6,t6,F6,R6,u6,a6,d3,mult)]:
    balanced = pc(t,k)==(1<<(k-1))
    for label,valid in [("deg3",d),("all relevant",d&(a==k)),("balanced",d&balanced),
                        ("unate",d&u),("balanced unate",d&u&balanced)]:
        print(k,label,"count",w[valid].sum(),end="; ")
        for name,c in [("F",f),("R",r)]:
            if valid.any():
                m=c[valid].max()
                ix=np.flatnonzero(valid&(c==m))[0]
                print(name,f"{m}/{1<<k}",hex(int(t[ix])),"attainers",w[valid&(c==m)].sum(),end="; ")
        print()
```
