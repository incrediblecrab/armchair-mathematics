```python
from itertools import product
from functools import lru_cache
from collections import Counter
from math import comb, prod

A = [(0,0,0), (0,1,1), (1,0,1), (1,1,0), (1,1,1)]
J = [(0,1,2), (0,1,2), (0,1,2,3), (3,4), (3,4)]
cap = [7*len(js) for js in J]
assert sum(cap) == (7+6)*8-6 == 98

def shear(t, a):
    x,y,z = a
    return ((x+t*y)%8, (y+t*z)%8, (z+t*(x+t*y))%8)

def enc(v):
    return sum((c%8) << (3*d) for d,c in enumerate(v))

V = [tuple((i >> (3*d)) & 7 for d in range(3)) for i in range(512)]
FULL = (1 << 512)-1
MASK = {(d,s): sum(1 << i for i,v in enumerate(V) if v[d] < 8-s)
        for d in range(3) for s in range(1,8)}
SH = [[(MASK[d,s], FULL ^ MASK[d,s], s << (3*d), (8-s) << (3*d))
       for d,s in enumerate(v) if s] for v in V]

def shift(b, i):
    for lo,hi,l,r in SH[i]:
        b = ((b & lo) << l) | ((b & hi) >> r)
    return b

@lru_cache(32768)
def add(a,b):
    if not a or not b:
        return 0
    na,nb = a.bit_count(),b.bit_count()
    if na+nb > 512:
        return FULL
    if na > nb:
        a,b = b,a
    out = 0
    while a and out != FULL:
        bit = a & -a
        out |= shift(b,bit.bit_length()-1)
        a ^= bit
    return out

@lru_cache(None)
def row(i,t):
    labels = [shear(t,A[j]) for j in J[i]]
    reps = [{} for _ in range(cap[i]+1)]
    for x in product(range(8),repeat=len(labels)):
        v = enc(sum(c*a[d] for c,a in zip(x,labels)) for d in range(3))
        reps[sum(x)].setdefault(v,x)
    bits = tuple(sum(1 << v for v in m) for m in reps)
    return bits,reps

D = [[row(i,t)[0] for t in range(8)] for i in range(5)]
# Check N_8=0 directly: an eight-term zero in the Boolean left
# coordinates must be confined to one row, since each coordinate sum is 0 or 8.
assert all(not (d[8] & 1) for bank in D for d in bank)

def margins(lam):
    return [n for n in product(*(range((lam*c)%8, h+1, 8)
                                  for c,h in zip((-1,1,1,1,-2),cap)))
            if sum(n) == 56]

M = [margins(l) for l in range(8)]
for ms in M:
    ms.sort(key=lambda n: -prod(D[i][0][a].bit_count() for i,a in enumerate(n)))
print("margin counts by lambda:",list(map(len,M)),flush=True)

def at(ds,n):
    a,b,c,d,e = (s[k] for s,k in zip(ds,n))
    return add(add(add(a,b),c),add(d,e))

def layer(ds,l):
    h = 0
    for n in M[l]:
        h |= at(ds,n)
        if h == FULL:
            break
    return h

def witness(ts):
    ds = [D[i][t] for i,t in enumerate(ts)]
    for l in range(8):
        for n in M[l]:
            if not (at(ds,n) & 1):
                continue
            suffix = [0]*5 + [1]
            for i in reversed(range(5)):
                suffix[i] = add(ds[i][n[i]],suffix[i+1])
            target = (0,0,0)
            profile = []
            for i,t in enumerate(ts):
                for v,x in row(i,t)[1][n[i]].items():
                    w = tuple((u-a)%8 for u,a in zip(target,V[v]))
                    if (suffix[i+1] >> enc(w)) & 1:
                        target = w
                        profile.append(x)
                        break
                else:
                    raise AssertionError("witness reconstruction failed")
            total = [0]*6
            weight = 1
            for i,(t,x) in enumerate(zip(ts,profile)):
                for j,c in zip(J[i],x):
                    g = A[i]+shear(t,A[j])
                    for d in range(6):
                        total[d] += c*g[d]
                    weight *= comb(7,c)
            assert sum(map(sum,profile)) == 56 and all(v%8 == 0 for v in total)
            return l,n,profile,total,weight

h0sizes = Counter()
base_fail = []
shift_fail_count = 0
first_shift_fail = None
exceptional = []
for tail in product(range(8),repeat=4):
    ts = (0,)+tail
    ds = [D[i][t] for i,t in enumerate(ts)]
    h0 = layer(ds,0)
    h0sizes[h0.bit_count()] += 1
    if h0 & 1:
        continue
    hs = [h0]+[layer(ds,l) for l in range(1,8)]
    if not any(h & 1 for h in hs):
        base_fail.append(ts)
    bad = [v for v in V if all(not ((h >> enc(-l*a for a in v)) & 1)
                                for l,h in enumerate(hs))]
    shift_fail_count += len(bad)
    if bad and first_shift_fail is None:
        first_shift_fail = (ts,bad[0],[h.bit_count() for h in hs],
                            [enc(-l*a for a in bad[0]) for l in range(8)])
    exceptional.append((ts,[h.bit_count() for h in hs],len(bad)))

print("H0 size histogram:",sorted(h0sizes.items()))
print("H0 misses zero:",len(exceptional),"first few:",exceptional[:4])
print("untranslated tables with N56=0:",len(base_fail),"first:",base_fail[:1])
print("row-1 translated parameter pairs with N56=0:",shift_fail_count,
      "out of",4096*512,"first (shears, translation, layer sizes, excluded indices):",
      first_shift_fail)
for ts in [(0,0,0,0,0),(0,1,2,3,4)]:
    print("witness (shears; lambda, margins, cell counts, integer sums, indexed subtotal):",
          ts,witness(ts))
```
