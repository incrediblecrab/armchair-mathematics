```python
from math import isqrt, comb
from time import monotonic
import numpy as np

n, p = 8266, 4133
start = monotonic()
B = [1]
for k in range(1, p):
    B.append(-B[-1]*(n-k+1)//k)

bands = []
for q in range(n//3+1, n):
    if q != p and all(q % i for i in range(2, isqrt(q)+1)):
        bands.append((q, n % q, min(q, p)))

U = np.uint64
ones = sum(1 << (16*j) for j in range(4))
high = U(ones << 15)
def possible(q, ks):
    # Return the union of right masks participating in ANY modular solution.
    # Reflection makes this also the union of the participating left masks.
    bias = U((32768-q)*ones)
    def add(a,b):
        s = a+b
        return s-(((s+bias)&high)>>U(15))*U(q)
    def pack(row):
        return U(sum((w%q) << (16*j) for j,w in enumerate(row)))
    def sums(cols):
        x = np.empty(1 << len(cols), dtype=U)
        x[0] = 0
        for j,c in enumerate(cols):
            x[1<<j:2<<j] = add(x[:1<<j],c)
        return x
    l, r = [], []
    for k in ks:
        row = [(B[k]%q)*pow(k-p,j,q)%q for j in range(4)]
        l.append(pack(row))
        r.append(pack([-row[0], row[1], -row[2], row[3]]))
    x = sums(l)
    x.sort()
    cut = min(16,len(ks))
    lo, hi = sums(r[:cut]), sums(r[cut:])
    union = nhit = 0
    step = max(1, (1<<18)//len(lo))
    for j in range(0,len(hi),step):
        y = add(hi[j:j+step,None],lo[None,:]).ravel()
        # Sorting each batch accelerates the search in the large sorted array.
        perm = np.argsort(y) if len(ks)>=19 else None
        z = y if perm is None else y[perm]
        at = np.searchsorted(x,z)
        np.minimum(at,len(x)-1,out=at)
        hit, = np.nonzero(x[at]==z)
        nhit += len(hit)
        if len(hit):
            masks = hit if perm is None else perm[hit]
            union |= int(np.bitwise_or.reduce(masks + (j<<cut)))
    assert nhit >= 1
    return union, nhit

# Reuse only the certified zero pairs from turn 2. A zero pair means BOTH
# bits vanish. Keep noncontiguous deductions instead of discarding a prime
# as soon as its projection admits a nonzero assignment.
zero = np.zeros(p,dtype=bool)
zero[:121] = True
zero[p-60:] = True
failed = set()
steps = []
while monotonic()-start < 220:
    free = np.flatnonzero(~zero)
    if not len(free):
        break
    choices = []
    for q,h,c in bands:
        m = int(free.searchsorted(h,side="right") + len(free)-free.searchsorted(c))
        if not 1 <= m <= 24:
            continue
        ks = tuple(map(int,free[(free<=h)|(free>=c)]))
        if (q,ks) not in failed:
            choices.append((m,q,ks))
    if not choices:
        break
    m,q,ks = min(choices)
    union,nhit = possible(q,ks)
    forced = [k for i,k in enumerate(ks) if not (union>>i)&1]
    if forced:
        zero[forced] = True
        steps.append((q,m,nhit,len(forced)))
    else:
        failed.add((q,ks))
    if m>=17:
        print("prime, free pairs, surviving right masks, forced zero pairs:",
              q,m,nhit,len(forced),flush=True)

free = np.flatnonzero(~zero)
print("steps (prime, input pairs, surviving right masks, new zero pairs):",steps)
if not len(free):
    print("Both branches exhausted: only the normalized constant remains.")
else:
    a,b = int(free[0])-1, p-int(free[-1])-1
    print("certified radii",a,b,"extra zero pairs",np.flatnonzero(zero[a+1:p-b])+a+1)
    upcoming = []
    for q,h,c in bands:
        ks = tuple(map(int,free[(free<=h)|(free>=c)]))
        if ks:
            upcoming.append((len(ks),q,h,p-c,(q,ks) in failed))
    print("next (free pairs, prime, outer radius, center radius, stalled):",
          sorted(upcoming)[:12])
print("elapsed seconds",round(monotonic()-start,1))
```
