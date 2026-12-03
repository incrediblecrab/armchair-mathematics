```python
import itertools as it
import time
from collections import Counter
from fractions import Fraction
import numpy as np

# Every odd Boolean function on six bits is uniquely z*h(z*x) for an
# arbitrary five-bit h. Quotient its first four-bit slice by symmetries
# extending to both slices. Unlike the cubic search, impose no degree cap.
start = time.monotonic()
masks = np.arange(65536)
bits = np.arange(16)
W = (1-2*((masks[:,None]>>bits)&1)).astype(np.int16)
for k in (1,2,4,8):
    v = W.reshape(-1,2*k)
    l,r = v[:,:k].copy(),v[:,k:].copy()
    v[:,:k],v[:,k:] = l+r,l-r

perms = []
for pi in it.permutations(range(4)):
    xs = np.array([sum(((x>>i)&1)<<pi[i] for i in range(4)) for x in range(16)])
    perms.extend(xs^a for a in range(16))
perms = np.array(perms)
seen = set()
reps = []
for h in range(65536):
    if h in seen: continue
    orbit = ((h>>perms)&1) @ (1<<bits)
    orb = set(orbit.tolist()) | set((65535^orbit).tolist())
    reps.append((h,len(orb)))
    seen.update(orb)

odd = [s for s in range(64) if s.bit_count()%2]
sing = [odd.index(1<<i) for i in range(6)]
top = [i for i,s in enumerate(odd) if s.bit_count()==5]
large = [i for i,s in enumerate(odd) if s.bit_count()>=3]
inc = np.array([[(s>>i)&1 for i in range(6)] for s in odd],dtype=np.int16)
idx = np.array(odd)%16
sg = np.array([1 if s&16==0 else -1 for s in odd],dtype=np.int16)
signedW = W[:,idx]*sg
counter = Counter()
exceptions = {}
# For a uniformly sampled multiset of T supported rows with incidence
# counts c_i, the exact squared dual bound is (T/1024)*sum_i b_i²/c_i
# where b_i are unsigned singleton numerators. Each c_i is at most 15
# for our choice of nonsingleton rows (indeed 10 triples + 5 quintuples).
D = 720720
div = np.array([0]+[D//i for i in range(1,17)],dtype=np.int64)
assert all(D%i==0 for i in range(1,17))
for h,mult in reps:
    w = signedW+W[h,idx]
    b = np.abs(w[:,sing]).T.copy().T
    ids = np.flatnonzero(b.sum(axis=1)>32)
    counter["L1"] += mult*(65536-len(ids))
    for label,cols in [("quintuples",top),("triples and quintuples",large)]:
        nz = (w[np.ix_(ids,cols)]!=0).astype(np.int16)
        counts = nz @ inc[cols]
        T = nz.sum(axis=1)
        a = b[ids]
        ok = (np.all((counts!=0)|(a==0),axis=1) &
              (T*(a*a*div[counts]).sum(axis=1)<=1024*D))
        counter[label] += mult*int(ok.sum())
        ids = ids[~ok]
    counter["exceptional tables"] += mult*len(ids)
    if len(ids):
        codes = (w[ids]!=0).astype(np.int64) @ (1<<np.arange(32,dtype=np.int64))
        uniq = np.unique(np.column_stack((b[ids],codes)),axis=0)
        for rec in uniq.tolist():
            a,code = rec[:6],rec[6]
            perm = sorted((i for i in range(6) if a[i]),key=lambda i:-a[i])
            rows = {sum(((s>>i)&1)<<j for j,i in enumerate(perm))
                    for k,s in enumerate(odd) if code>>k&1}
            rows = tuple(sorted(s for s in rows if not any(t!=s and t&s==s for t in rows)))
            exceptions[(tuple(a[i] for i in perm),rows)] = True
print("Four-bit slice orbits",len(reps),"tables accounted for",sum(counter.values()),
      "out of",2**32,"batch certificate counts",dict(counter),flush=True)

unresolved = []
exact = Counter()
for b,rows in exceptions:
    M = np.array([[(s>>i)&1 for i in range(len(b))] for s in rows])
    B = np.array(b)/32
    c = M.sum(axis=0)
    T = len(rows)
    for k in range(4000):
        if T*np.sum(B*B/c)<=1+1e-12:
            val = sum(Fraction(T*v*v,1024*int(t)) for v,t in zip(b,c))
            if val<=1:
                exact[len(b)]+=1
                break
        c += M[np.argmax(M @ ((B/c)**2))]
        T += 1
    else:
        unresolved.append((b,rows))
print("Exceptional signatures",len(exceptions),"certified",dict(exact),
      "unresolved",len(unresolved),unresolved[:12],"seconds",round(time.monotonic()-start,1))
```
