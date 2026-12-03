```python
from math import comb
from itertools import product, groupby
import numpy as np

def c(r, i):
    return (-1)**i * comb(r, i) if 0 <= i <= r else 0

patterns = [b for b in product((0, 1), repeat=9)
            if sum(c(8, j)*b[j] for j in range(9)) % 1031 == 0]

def propagate(n, f):
    for s in range(n-8248+1):
        ix = [s+1031*j for j in range(9)]
        opts = [b for b in patterns if all(k not in f or f[k] == v for k,v in zip(ix,b))]
        if not opts:
            return False
        for k, col in zip(ix, zip(*opts)):
            if min(col) == max(col):
                f[k] = col[0]
    return True

def vectors(cols, p):
    a = np.zeros((1 << len(cols), 4), dtype=np.int64)
    for j, v in enumerate(cols):
        h = 1 << j
        a[h:2*h] = (a[:h] + v) % p
    return a

def join(n, p, f):
    m = n-3
    a, r = divmod(m, p)
    assert a < p and r+3 < p
    cols = {}
    for j in range(a+1):
        for i in range(r+4):
            k = j*p+i
            cols[k] = [c(a,j)*c(r,i-s) % p for s in range(4)]
    fixed = np.array([sum(v[s]*f[k] for k,v in cols.items() if k in f) % p
                      for s in range(4)], dtype=np.int64)
    free = sorted(cols.keys()-f.keys())
    mid = len(free)//2
    assert len(free) <= 28, (p, len(free))
    left = vectors([cols[k] for k in free[:mid]], p)
    right = vectors([cols[k] for k in free[mid:]], p)
    radix = np.array([p**j for j in range(4)], dtype=np.int64)
    keys = left @ radix
    order = np.argsort(keys)
    keys = keys[order]
    want = ((-right-fixed) % p) @ radix
    low = np.searchsorted(keys, want)
    high = np.searchsorted(keys, want, side="right")
    for h in np.flatnonzero(high > low):
        for pos in range(low[h], high[h]):
            mask = int(order[pos]) | (int(h) << mid)
            g = f.copy()
            g.update((k, (mask >> j) & 1) for j,k in enumerate(free))
            assert all(sum(v[s]*g[k] for k,v in cols.items()) % p == 0 for s in range(4))
            if propagate(n, g):
                yield g

def rangelist(ks):
    out = []
    for _,grp in groupby(enumerate(sorted(ks)), lambda t:t[1]-t[0]):
        vals = [v for i,v in grp]
        out.append((vals[0], vals[-1]))
    return out

for n in (8249, 8251, 8250, 8248):
    length = n-8147+1
    states = []
    for label in ('zero', 'alternating', 'split'):
        f = {}
        for i in range(length):
            f[i] = i%2 if label == 'alternating' else 0
            f[n-i] = (1-(n-i)%2 if label == 'alternating' else int(label=='split'))
        if propagate(n, f):
            states.append(f)
            print(n, "8147 seed compatible:", label, flush=True)
    for p in (4111,4099,4093,4091,4079,4073):
        states = [g for f in states for g in join(n,p,f)]
        print(n,p,"matches",len(states),"known-one counts",[sum(g.values()) for g in states][:24],flush=True)
    for g in states[:16]:
        print("final",n,"known intervals",rangelist(g),
              "ones",rangelist(k for k in g if g[k]),flush=True)
```
