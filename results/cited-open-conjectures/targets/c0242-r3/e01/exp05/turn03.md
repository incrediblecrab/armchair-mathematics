```python
import math
import time
from bisect import bisect_left, bisect_right
from collections import Counter
import numpy as np

# Complement the radius-capped search: at each dimension include every
# radius through m, even for the outermost occupied pair.
MASK = (1 << 64) - 1
LOW = (1 << 18) - 1
start = time.monotonic()
totals = Counter()
samples = []

def search(m):
    # N is increasing, with N[d] = -binom(2m,m-d).
    N = [0]*(m+1)
    N[m] = -1
    for d in range(m,0,-1):
        N[d-1] = N[d]*(m+d)//(m-d+1)
    H = np.array([(-v) & MASK for v in N], dtype=np.uint64)
    possible = np.zeros(LOW+1, dtype=np.bool_)
    possible[H & np.uint64(LOW)] = True
    lookup = {}
    for d in range(1,m+1):
        lookup.setdefault(int(H[d]), []).append(d)

    counts = Counter()
    batch = []
    def flush():
        if not batch:
            return
        a,b,c,first,num = np.array(batch, dtype=np.int64).T
        ends = np.cumsum(num)
        idx = np.repeat(np.arange(len(num)), num)
        e = first[idx] + 2*(np.arange(ends[-1])-(ends-num)[idx])
        # Arithmetic modulo 2^64 is a rejection filter only.
        target = (H[b]+H[c]-H[a])[idx] - H[e]
        counts['quadruples'] += len(e)
        for t in np.flatnonzero(possible[target & np.uint64(LOW)]):
            for f in lookup.get(int(target[t]), ()):
                i = idx[t]
                aa,bb,cc,ee = map(int,(a[i],b[i],c[i],e[t]))
                if f <= ee or (f-ee)%2:
                    continue
                ds = (aa,bb,cc,ee,f)
                V = [-s*N[d] for s,d in zip((1,-1,-1,1,1),ds)]
                if sum(V):
                    continue
                counts['zeroth equalities'] += 1
                g = math.gcd(*V)
                V = [v//g for v in V]
                s2 = sum(v*d*d for v,d in zip(V,ds))
                if len(samples) < 6:
                    samples.append((2*m,ds,s2 % 1000000007))
                if not s2:
                    s4 = sum(v*d**4 for v,d in zip(V,ds))
                    assert s4>0
                    counts['both equalities'] += 1
                    print("COUNTEREXAMPLE n,radii,primitive weights,moments",
                          2*m,ds,V,(0,0,s4),flush=True)
        batch.clear()

    for a in range(1,m-5):
        # Necessarily B_a < B_b+B_c < 2B_b.
        if 2*N[a+1] >= N[a]:
            break  # B_{a+1}/B_a decreases with a.
        for b in range(a+1,m-4,2):
            diff = N[b]-N[a]
            if 2*N[b] >= N[a]:
                break
            cstop = bisect_left(N,-diff,b+2,m-2)
            for c in range(b+2,cstop,2):
                counts['positive remainders'] += 1
                negU = N[c]+diff  # -U, where U=B_b+B_c-B_a=B_e+B_f
                # e>c, B_e<U<2B_e, and e has a's parity.
                first = bisect_right(N,negU,c+1,m-1)
                first += (first-a)%2
                stop = bisect_left(N,(negU+1)//2,first,m-1) if first<m-1 else first
                num = (stop-first+1)//2
                if num:
                    batch.append((a,b,c,first,num))
                    if len(batch)==4096:
                        flush()
    flush()
    return counts

last = 4096
for m in range(4097,8193):
    if time.monotonic()-start > 220:
        break
    totals.update(search(m))
    last=m
    if (m-4096)%100==0:
        print("through m",m,dict(totals),flush=True)
print("COMPLETE for all radii and every even n in", (8194,2*last),
      "counts",dict(totals),"both",totals['both equalities'],
      "sample (n,radii,primitive second moment mod 1000000007)", samples,
      flush=True)
```
