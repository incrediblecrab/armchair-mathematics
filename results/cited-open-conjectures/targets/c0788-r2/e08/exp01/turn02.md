```python
from itertools import product, combinations
from collections import Counter
from math import prod, comb
import numpy as np

profiles = [
    (0,0,0,1,4,4,4,4),
    (0,0,1,3,4,4,4,1),
    (0,0,1,4,3,4,4,1),
]
dirs = [(a,1) for a in range(8)] + [(1,b) for b in (0,2,4,6)]
def weight(h):
    return 48*(h%8 == 0) - 12*(h%4 == 0) - 3*(h%2 == 0) - 1
for x,y in product(range(8), repeat=2):
    assert sum(weight(a*x+b*y) for a,b in dirs) == 384*int(x == y == 0)

# Low nibble: possible horizontal sums mod 4. High nibble: possible
# sums with exactly one point selected in at least one doubled fibre.
def convolve(a,b):
    v = 0
    for i,j in product(range(4), repeat=2):
        if (a >> i) & (b >> j) & 1:
            v |= 1 << ((i+j)%4)
    return v
M = [[convolve(a,b) for b in range(16)] for a in range(16)]
join = np.array([
    [M[a&15][b&15] | ((M[a>>4][b&15] | M[a&15][b>>4]) << 4)
     for b in range(256)] for a in range(256)], dtype=np.uint8)

pats = {}
states = {}
for m in (1,3,4):
    pats[m] = [p for p in product(range(3), repeat=4) if sum(p) == m]
    states[m] = np.zeros((m+1,len(pats[m])), dtype=np.uint8)
    for i,p in enumerate(pats[m]):
        for k in product(*(range(v+1) for v in p)):
            z = 1 << (sum(r*n for r,n in enumerate(k)) % 4)
            exchange = any(v == 2 and n == 1 for v,n in zip(p,k))
            states[m][sum(k),i] |= z | ((z << 4) if exchange else 0)

def recount(pts):
    assert len(pts) == len(set(pts))
    return sum(sum(x for x,y in s)%8 == 0 and sum(y for x,y in s)%8 == 0
               for s in combinations(pts,8))

def lift(ms, ys, ids, inc, masks):
    base, varmask, pairs = [], 0, []
    for m,i in zip(ms,ids):
        for r,v in enumerate(pats[m][int(i)]):
            if v == 1:
                varmask |= 1 << len(base)
                base.append(r)
            elif v == 2:
                pairs.append(len(base))
                base.extend((r,r+4))
    # Fully selected doubled fibres contribute their high bit in base.
    sums = inc @ np.array(base, dtype=np.uint8)
    basis = {}
    tested = 0
    for j in np.flatnonzero((sums & 3) == 0):
        s = masks[j]
        assert all(((s >> i) & 3) in (0,3) for i in pairs)
        rhs = 1 ^ ((int(sums[j]) >> 2) & 1)
        e = ((s & varmask) << 1) | rhs
        tested += 1
        while e > 1:
            p = e.bit_length()-1
            if p not in basis:
                basis[p] = e
                break
            e ^= basis[p]
        if e == 1:
            return None, tested, bool(pairs)
    sol = 1
    for p,e in sorted(basis.items()):
        if (e & sol).bit_count() & 1:
            sol |= 1 << p
    pts = [((x+4*((sol >> (i+1))&1))%8,y) for i,(x,y) in enumerate(zip(base,ys))]
    assert len(pts) == 17 and recount(pts) == 0
    return pts, tested, bool(pairs)

total = Counter()
for c in profiles:
    rows = [y for y,m in enumerate(c) if m]
    ms = [c[y] for y in rows]
    ys = [y for y in rows for _ in range(c[y])]
    occs = [k for k in product(*(range(m+1) for m in ms))
            if sum(k) == 8 and sum(y*n for y,n in zip(rows,k))%8 == 0]
    occs.sort(key=lambda k: -sum(n*(m-n) for m,n in zip(ms,k)))
    subs = [s for s in combinations(range(17),8) if sum(ys[i] for i in s)%8 == 0]
    masks = [sum(1 << i for i in s) for s in subs]
    inc = np.array([[(s >> i)&1 for i in range(17)] for s in masks], dtype=np.uint8)
    widths = [len(pats[m]) for m in ms]
    count = prod(widths)
    ctr = Counter(raw=count)
    max_eq = 0
    for start in range(0,count,65536):
        n = np.arange(start,min(start+65536,count),dtype=np.int32)
        ids = np.empty((len(n),len(ms)),dtype=np.uint8)
        for i,w in enumerate(widths):
            ids[:,i] = n%w
            n //= w
        for k in occs:
            v = None
            for i,(m,ki) in enumerate(zip(ms,k)):
                if ki:
                    w = states[m][ki,ids[:,i]]
                    v = w if v is None else join[v,w]
            keep = (v & 16) == 0
            if not keep.all():
                ids = ids[keep]
            if not len(ids):
                break
        for idx in ids:
            pts, tested, has_pair = lift(ms,ys,idx,inc,masks)
            max_eq = max(max_eq,tested)
            ctr['passed_exchange'] += 1
            ctr['passed_exchange_with_double'] += int(has_pair)
            if pts is None:
                ctr['inconsistent'] += 1
            else:
                print("COUNTEREXAMPLE:", pts, "N =", recount(pts), flush=True)
                raise SystemExit
    ctr['exchange_rejected'] = count-ctr['passed_exchange']
    assert ctr['exchange_rejected'] + ctr['inconsistent'] == count
    total.update(ctr)
    print(c, dict(ctr), "max equations before contradiction:", max_eq, flush=True)

assert total['raw'] == 4033092
print("TOTAL:", dict(total))
control = list(product(range(8),(0,1)))
print("direct controls: two full rows N =", recount(control),
      "; adding (0,2) gives N =", recount(control+[(0,2)]),
      "among", comb(17,8), "subsets")
```
