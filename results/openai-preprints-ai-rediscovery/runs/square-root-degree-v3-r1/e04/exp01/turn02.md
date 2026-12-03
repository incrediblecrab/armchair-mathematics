```python
import numpy as np, itertools, math
from collections import defaultdict, Counter

def cube(n):
    x=np.arange(1<<n)
    bits=(x[:,None]>>np.arange(n))&1
    w=bits.sum(1)
    return x,bits,w,1-2*(w[x[:,None]&x[None,:]]%2)

def npn4():
    x,bits,w,W=cube(4)
    perms=np.array([bits[:,p]@(1<<np.arange(4)) for p in itertools.permutations(range(4))])
    actions=(perms[:,None,:]^x[None,:,None]).reshape(-1,16)
    seen=set()
    for c in range(65536):
        if c in seen: continue
        F=(c>>x)&1
        orbit=F[actions]@(1<<x)
        seen.update(orbit); seen.update(65535-orbit)
        yield c

def canonizer(n):
    x,bits,w,W=cube(n)
    perms=np.array([bits[:,p]@(1<<np.arange(n)) for p in itertools.permutations(range(n))])
    actions=(perms[:,None,:]^x[None,:,None]).reshape(-1,1<<n)
    def orbit(c):
        codes=((c>>x)&1)[actions]@(1<<x)
        return np.concatenate([codes,(1<<(1<<n))-1-codes])
    return orbit

x,bits,w,W=cube(4)
table=((np.arange(65536)[:,None]>>x)&1)@W
groups=defaultdict(list)
indices=np.flatnonzero(w>=3)
for c in np.flatnonzero(table[:,-1]==0):
    groups[tuple(table[c,indices])].append(int(c))
orb=canonizer(5); known=set(); reps=[]
for c in npn4():
    if table[c,-1]: continue
    for b in groups[tuple(table[c,indices])]:
        v=c+(b<<16)
        if v in known: continue
        o=orb(v); known.update(o); reps.append(int(min(o)))
x5,bits5,w5,W5=cube(5)
out=defaultdict(list)
for c in sorted(reps):
    spec=((c>>x5)&1)@W5; sup=np.flatnonzero(spec)
    nrel=int(int(np.bitwise_or.reduce(sup,initial=0)).bit_count())
    out[(nrel,max(w5[sup],default=0))].append(hex(c))
print("NPN class counts:",{k:len(v) for k,v in out.items()})
print("5-relevant cubic representatives:",out[(5,3)])
```
