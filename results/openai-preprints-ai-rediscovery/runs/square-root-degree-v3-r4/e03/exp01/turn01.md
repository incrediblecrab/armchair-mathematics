```python
import itertools
from collections import Counter
from fractions import Fraction as F
import numpy as np

def walsh(v):
    w = v.copy()
    d = 1
    while d < w.shape[1]:
        t = w.reshape(w.shape[0], -1, 2*d)
        u, z = t[:,:,:d].copy(), t[:,:,d:].copy()
        t[:,:,:d], t[:,:,d:] = u+z, u-z
        d *= 2
    return w

def certify(a, M):
    target = sum((1<<i) for i,x in enumerate(a) if x)
    if target in M:
        return 'cover', sum(x*x for x in a)
    def score(ms):
        return sum(x*x*len(ms)/p for i,x in enumerate(a) if x
                   for p in [sum(m>>i&1 for m in ms)]) if (
                       all(not x or any(m>>i&1 for m in ms) for i,x in enumerate(a))
                   ) else F(100)
    s = score(M)
    if s <= 1:
        return 'uniform-max', s
    for k in (2,3,4):
        for ms in itertools.combinations_with_replacement(M,k):
            s = score(ms)
            if s <= 1:
                return 'multiset'+str(k), s
    return 'unresolved', score(M)

def run(n, tt, label):
    N = 1<<n
    w = walsh(tt)
    assert np.all(w[:,0] == 0)
    full = N-1
    b = w[:, [1<<i for i in range(n)]] != 0
    active = (b * (1<<np.arange(n))).sum(axis=1)
    covered = np.any((w!=0) & ((np.arange(N)[None,:] & active[:,None])==active[:,None]), axis=1)
    hist=Counter({'cover':int(covered.sum())})
    certs={}
    examples={}
    for j in np.flatnonzero(~covered):
        A=int(active[j])
        sets={int(t)&A for t in np.flatnonzero(w[j])}
        M=tuple(sorted(t for t in sets if not any(t!=s and t&s==t for s in sets)))
        a=tuple(F(abs(int(w[j,1<<i])),N) for i in range(n))
        key=(a,M)
        if key not in certs:
            certs[key]=certify(a,M)
        c,s=certs[key]
        hist[c]+=1
        if c not in examples or s>examples[c][0]:
            examples[c]=(s,a,M,hex(sum(1<<int(i) for i in np.flatnonzero(tt[j]<0))))
    print(label,'gates',len(tt),'noncover signatures',len(certs),'hist',dict(hist))
    print('examples',examples)
    if len(tt)==1:
        print('singletons',w[0,[1<<i for i in range(n)]].tolist(),'support',np.flatnonzero(w[0]).tolist())

mask=0x8007135715371ffe
run(6,np.array([[1-2*(mask>>i&1) for i in range(64)]],dtype=np.int16),'six-bit mask')
tt=np.ones((12870,16),dtype=np.int16)
for j,c in enumerate(itertools.combinations(range(16),8)):
    tt[j,list(c)]=-1
run(4,tt,'balanced four')
half=(1-2*((np.arange(65536,dtype=np.int32)[:,None]>>np.arange(16))&1)).astype(np.int16)
run(5,np.concatenate((half,-half[:,::-1]),axis=1),'antipodal five')
```
