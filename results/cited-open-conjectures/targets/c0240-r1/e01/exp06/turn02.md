```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
import numpy as np

def necklaces(n):
    a = [0]*(n+1)
    def visit(t,p):
        if t > n:
            if n % p == 0:
                yield sum(a[i] << (i-1) for i in range(1,n+1))
            return
        a[t] = a[t-p]
        yield from visit(t+1,p)
        if a[t-p] == 0:
            a[t] = 1
            yield from visit(t+1,t)
    yield from visit(1,1)

def rot(b,j,n):
    return ((b << j) | (b >> (n-j))) & ((1 << n)-1)

def unions(v):
    a = np.zeros(128,dtype=np.int32)
    for i,b in enumerate(v):
        z = 1 << i
        a[z:2*z] = a[:z] | b
    return a

@lru_cache(None)
def rule(two,p):
    k = 7+7*two
    y = np.arange(1 << k,dtype=np.int32)
    orbit = np.zeros(len(y),dtype=bool)
    star = (y & 1) != 0
    for j in range(7):
        line = rot(11,j,7) | ((1 << (7+j)) if two else 0)
        ph = rot(p & 127,j,7) | (rot(p >> 7,j,7) << 7)
        orbit |= (y & line) == line
        star &= (y & ph) != 0
    c = (orbit | star).astype(np.int32)
    for j in range(k):
        a = c.reshape(-1,2,1 << j)
        a[:,1,:] -= a[:,0,:]
    ix = np.flatnonzero(c)
    return (ix & 127).astype(np.intp), (ix >> 7).astype(np.intp), c[ix]

m,n = 3,21
full = (1 << n)-1
weight = np.fromiter((1 << (n-i.bit_count()) for i in range(1 << n)),
                     count=1 << n,dtype=np.int64)
reps = [b for b in necklaces(n) if 0 < b < full]
assert len(reps) == 99878  or len(reps) == sum(
    1 << __import__("math").gcd(j,n) for j in range(n))//n - 2
for s in (0,1,2):
    counts, four, leaders = Counter(), Counter(), {}
    for b in reps:
        h = [j*m for j in range(7)]
        v = [rot(b,j,n) for j in h]
        vs = [rot(q,s,n) for q in v] if s else []
        a = v[0] | v[1] | v[3] | (vs[0] if s else 0)
        blocks = [rot(a,j,n) for j in h]
        p = sum(1 << j for j,q in enumerate(v+vs) if q & a == q)
        target = 1 << (n-b.bit_count())
        genuine = (p & 127) != 127
        if not genuine:
            N = target
        else:
            lo,hi,c = rule(bool(s),p)
            u = unions(v)[lo]
            if s:
                u |= unions(vs)[hi]
            N = int(c @ weight[u])
        status = "above" if N > target else "equal" if N == target else "below"
        counts[status] += 1
        if b.bit_count() >= 4 and genuine:
            four[status] += 1
            ratio = Fraction(N,target)
            for label,ok in (("genuine",True), ("strict",N < target)):
                if not ok or (label in leaders and ratio <= leaders[label][0]):
                    continue
                ub = unions(blocks)
                orb = sum((-1 if j.bit_count()%2 == 0 else 1)*int(weight[ub[j]])
                          for j in range(1,128))
                inside_orb = sum((-1 if j.bit_count()%2 == 0 else 1)*int(weight[b | ub[j]])
                                 for j in range(1,128))
                gain = orb-inside_orb
                leaders[label] = (ratio,[i for i in range(n) if b>>i&1],
                                  N,target,orb,N-orb,gain,target+gain-N,p)
        if N > target:
            print("COUNTEREXAMPLE",m,s,[i for i in range(n) if b>>i&1],
                  N,target,p,flush=True)
            break
    print("m,s =",m,s,"all necklace counts",dict(counts),
          "genuine with |B| >= 4",dict(four),flush=True)
    for label,row in leaders.items():
        print(label,"(ratio, B, N, target, orbit, added, gain, loss, P0)",row,flush=True)
    if counts["above"]:
        break
```
