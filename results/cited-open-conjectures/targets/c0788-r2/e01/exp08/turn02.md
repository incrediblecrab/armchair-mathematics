```python
import numpy as np
from random import Random
from itertools import product

# Exhaust all parallel-direction height tables at these primes, without
# enumerating horizontal starts or horizontal step sizes. For occupancy k
# in a bin the attainable horizontal sums contain a progression of width
# k*(L-k) in a nonzero step. Each unit step grows a nonempty proper sumset
# by at least one; total width >= p-1 therefore certifies every x.
def fast_patterns(p):
    rng = Random(260604+p)
    lens = [(p-1)//2]*4 + [(p+1)//2]*4
    patterns = set()
    def insert(k):
        if (sum(k) != 2*p or any(not 0 <= t <= L for t,L in zip(k,lens))
                or sum(t*(L-t) for t,L in zip(k,lens)) < p-1):
            return
        v = 0
        for i,t in enumerate(k):
            if t % 2:
                v ^= i % 4
        if not v:
            c = tuple((k[4*s+i]-k[4*s+3]) % p for s in range(2) for i in range(3))
            if any(c):
                inv = pow(next(x for x in c if x),-1,p)
                patterns.add(tuple(x*inv % p for x in c))
    base = [L//2 for L in lens]
    for i,j in product(range(8),repeat=2):
        k = base.copy()
        k[i] += 1
        k[j] += 1
        insert(k)
    for _ in range(42000):
        k = [rng.randrange(L+1) for L in lens[:-1]]
        insert(k+[2*p-sum(k)])
    ans = sorted(patterns)
    rng.shuffle(ans)
    return np.array(ans[:1100],dtype=np.int16)

def exact_widths(p,Y):
    H = []
    for row in (Y[:3],Y[3:]):
        H.extend([*row,(-sum(row))%p])
    N = 2*p
    D = np.full((N+1,4,p),-10000,dtype=np.int16)
    D[0,0,0] = 0
    for i,y in enumerate(H):
        L,v = (p-1)//2+i//4,i%4
        E = D.copy()
        for k in range(1,L+1):
            Q = D[:-k, np.arange(4)^(v if k%2 else 0), :]
            np.maximum(E[k:], np.roll(Q,(k*y)%p,axis=2)+k*(L-k),out=E[k:])
        D = E
    return int(D[N,0,0]), int(D[N-1].min())

def chunks(p):
    # First nonzero of six free height parameters normalized to 1.
    yield np.zeros((1,6),dtype=np.int16)
    for pivot in range(6):
        end = p**(5-pivot)
        for start in range(0,end,50000):
            t = np.arange(start,min(start+50000,end),dtype=np.int64)
            a = np.zeros((len(t),6),dtype=np.int16)
            a[:,pivot] = 1
            for d in range(pivot+1,6):
                a[:,d] = t%p
                t //= p
            yield a

print("p | normalized height tables | long-certified | short-certified instead | unresolved | first unresolved",flush=True)
for p in (3,5,7,11,13,17,19):
    patterns = fast_patterns(p)
    total = short_only = unresolved = 0
    first = None
    for a in chunks(p):
        total += len(a)
        for c in patterns:
            if len(a) < 6:
                break
            a = a[(a@c)%p != 0]
        for row in a.tolist():
            long,short = exact_widths(p,row)
            if long >= p-1:
                continue
            if short >= p-1:
                short_only += 1
            else:
                unresolved += 1
                if first is None:
                    first = (row,long,short)
    assert total == 1+(p**6-1)//(p-1)
    print(p,total,total-short_only-unresolved,short_only,unresolved,first,sep=" | ",flush=True)
```
