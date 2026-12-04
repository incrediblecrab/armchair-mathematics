```python
from math import isqrt
from collections import Counter
import numpy as np

n, p = 8266, 4133
# From the previous exact join: zero at endpoint distances <=a
# and center distances <=b, on both sides.
a, b = 12, 6
B = [1]
for k in range(1, p):
    B.append(-B[-1]*(n-k+1)//k)

def prime(q):
    return q >= 2 and all(q % i for i in range(2, isqrt(q)+1))

# Lucas support for n=q+h or n=2q+h. Each tuple gives the
# radius of its two outer bands and of its center band (if any).
bands = [(q, n % q, (p-q if q<p else 0))
         for q in range(n//3+1, n) if q != p and prime(q)]
U = np.uint64
ones = sum(1 << (16*j) for j in range(4))
high = U(ones << 15)
def pack(row, q):
    return U(sum((int(w)%q) << (16*j) for j,w in enumerate(row)))

def subset_keys(cols, q):
    out = np.empty(1 << len(cols), dtype=np.uint64)
    out[0] = 0
    bias = U((32768-q)*ones)
    for i,c in enumerate(cols):
        s = out[:1<<i] + c
        out[1<<i:2<<i] = s - (((s+bias) & high) >> U(15))*U(q)
    return out

def only_empty(q, ks):
    left, right = [], []
    for k in ks:
        row = [B[k] * pow(k-p,j,q) % q for j in range(4)]
        left.append(pack(row, q))
        right.append(pack([-row[0],row[1],-row[2],row[3]], q))
    x, y = subset_keys(left,q), subset_keys(right,q)
    if np.count_nonzero(x==0)!=1 or np.count_nonzero(y==0)!=1:
        return False
    return np.intersect1d(x,y).size == 1

def gaps(a,b,h,d):
    spans = [(a+1, min(h,p-b-1)), (max(a+1,p-d), p-b-1)]
    return [(lo,hi) for lo,hi in spans if lo<=hi]

used = Counter()
failed = set()
steps = []
while b < 900:
    choices = []
    for q,h,d in bands:
        sp = gaps(a,b,h,d)
        m = sum(hi-lo+1 for lo,hi in sp)
        if m and m <= 19 and (q,tuple(sp)) not in failed:
            choices.append((m,q,h,d,sp))
    if not choices:
        break
    m,q,h,d,sp = min(choices)
    ks = [k for lo,hi in sp for k in range(lo,hi+1)]
    if not only_empty(q,ks):
        failed.add((q,tuple(sp)))
        continue
    a,b = max(a,h),max(b,d)
    used[m] += 1
    steps.append((q,m,a,b))
    if len(steps)%25==0:
        print("progress",len(steps),steps[-1],flush=True)

print("certified radii",a,b,"steps",len(steps),"cost histogram",sorted(used.items()))
print("first and last steps",steps[:6],steps[-6:])
upcoming = []
for q,h,d in bands:
    sp = gaps(a,b,h,d)
    if sp:
        upcoming.append((sum(v-u+1 for u,v in sp),q,h,d,(q,tuple(sp)) in failed))
print("next (free reflection pairs, prime, outer radius, center radius, previously nonunique):",
      sorted(upcoming)[:12])
```
