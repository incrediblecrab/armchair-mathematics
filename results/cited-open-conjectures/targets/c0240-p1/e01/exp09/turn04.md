```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
import numpy as np

def ceildiv(x, y):
    return (x + y - 1) // y

# Use just the two bounds that also apply for unbounded m. Compute the
# full three-row histogram for every finite case they do not settle.
pending = defaultdict(list)
sieve = Counter()
for m in range(4, 109):
    if m % 3 == 0:
        continue
    for b in range(3, m):
        for a in range(2, b):
            n, k, h = 3*m, a+b, 3*m//2+1
            q = ceildiv(m-1, b) + min(ceildiv(m, a), 2*ceildiv(m, b))
            if b >= q+2:
                sieve["orientation pairs"] += 1
            elif k*(h-k-q) >= n:
                sieve["entropy"] += 1
            else:
                pending[a,b].append(m)
                sieve["full trace"] += 1
print("Finite sieve:", dict(sieve), flush=True)
print("Trace ranges (a,b,number,m_min,m_max):",
      [(a,b,len(ms),min(ms),max(ms)) for (a,b),ms in sorted(pending.items())],
      flush=True)

def histograms(a, b, ms):
    d, M = b+1, max(ms)
    width = 3*M+1
    mask = (1 << width)-1
    lens = np.indices((d,d,d))
    w = sum(((lens[i] >= a) & (lens[(i+1)%3] >= b)).astype(int)
            for i in range(3))
    shift = (w*width).astype(object)[...,None]
    reps = []
    for s in product(range(d), repeat=3):
        orb = {s, s[1:]+s[:1], s[2:]+s[:2]}
        if s == min(orb):
            reps.append((s, len(orb)))
    traces = dict.fromkeys(ms, 0)
    for start in range(0, len(reps), 12):
        batch = reps[start:start+12]
        diag = tuple(np.array([s[i] for s,_ in batch]) for i in range(3))
        diag += (np.arange(len(batch)),)
        v = np.zeros((d,d,d,len(batch)),dtype=object)
        v[diag] = 1
        for t in range(1, M+1):
            for axis in range(3):
                u = v.swapaxes(0, axis)
                p = np.empty_like(u)
                p[0] = u.sum(axis=0)
                p[1:b] = u[:b-1]
                p[b] = u[b-1]+u[b]
                v = p.swapaxes(0, axis)
            v = np.left_shift(v, shift)
            if t in traces:
                traces[t] += sum(x*mult for x,(_,mult) in zip(v[diag],batch))
    return {m: [(P >> (width*j)) & mask for j in range(3*m+1)]
            for m,P in traces.items()}

signs = Counter()
best_absolute = best_relative = best_increment = None
for (a,b),ms in sorted(pending.items()):
    for m,N in histograms(a,b,ms).items():
        n = 3*m
        star = 1 << (n-a-b)
        assert sum(N) == 1 << n
        assert sum(i*x for i,x in enumerate(N)) == n*star
        D = 0
        for r in range(1, (n+1)//2):
            D += r*(N[n-r]-N[r])
            assert D % n == 0
            signs[(D>0)-(D<0)] += 1
            aa = (D//n, m,a,b,r,D)
            rr = (Fraction(D,n*star), m,a,b,r,D)
            ii = (N[n-r]-N[r], m,a,b,r,D,N[r],N[n-r])
            best_absolute = aa if best_absolute is None else max(best_absolute, aa)
            best_relative = rr if best_relative is None else max(best_relative, rr)
            best_increment = ii if best_increment is None else max(best_increment, ii)
            if D > 0:
                print("POSITIVE", m,a,b,r,D,N, flush=True)
                raise SystemExit
        if (m,a,b) in {(4,2,3),(5,2,3),(7,2,3)}:
            print("Example:", (m,a,b), "N =", N, flush=True)
print("Exact threshold signs in remaining cases:", dict(signs))
print("Largest absolute gain (gain,m,a,b,r,D):", best_absolute)
print("Largest relative gain (gain/star,m,a,b,r,D):", best_relative)
print("Largest individual N[n-r]-N[r] (diff,m,a,b,r,D,N[r],N[n-r]):",
      best_increment)
```
