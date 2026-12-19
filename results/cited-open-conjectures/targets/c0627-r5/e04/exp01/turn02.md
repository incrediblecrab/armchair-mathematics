```python
from collections import defaultdict
from functools import lru_cache
from itertools import product, combinations_with_replacement
from math import comb
import numpy as np

L = 92
CUT = (1 << 93) - 1

# Test the same triples-only hypothesis with one fewer forced zero boundary.
tr = []
for p in range(16):
    edges = set()
    for x in product(*(range(4) if p >> t & 1 else (0,) for t in range(4))):
        n = sum(x)
        a = (-x[1]-x[3]) % 4
        for b in range(4):
            dst = (b+x[2]+x[3]) % 4 + 4*(n % 4)
            edges.add((a+4*b, dst, n))
    tr.append(sorted(edges))

def local(w, excluded):
    step = 1 + int(excluded)
    cap = 4*w - int(excluded)
    dp = np.zeros((1,16), dtype=np.uint64)
    dp[0,0] = 1
    for i in range(w-1):
        ps = range(0,16,step if i == 0 else 1)
        m = len(dp)
        nxt = np.zeros((len(ps)*m,16), dtype=np.uint64)
        for j,p in enumerate(ps):
            rows = nxt[j*m:(j+1)*m]
            for a,b,n in tr[p]:
                rows[:,b] |= dp[:,a] << n
        dp = nxt
    m = len(dp)
    reps = [{} for _ in range(cap+1)]
    freq = [0]*(cap+1)
    for p in range(16):
        lo = np.zeros(m, dtype=np.uint64)
        hi = np.zeros(m, dtype=np.uint64)
        for a,b,n in tr[p]:
            if b == 0:
                lo |= dp[:,a] << n
                if n and 3*cap >= 64:
                    hi |= dp[:,a] >> (64-n)
        for j,(low,high) in enumerate(zip(lo.tolist(),hi.tolist())):
            support = (p*m+j)*step
            h = support.bit_count()
            s = low | (high << 64)
            assert s & 1 and s.bit_length() <= 3*h+1
            freq[h] += 1
            reps[h].setdefault(s,support)
    assert freq == [comb(cap,h) for h in range(cap+1)]
    common = []
    for row in reps:
        c = CUT
        for s in row:
            c &= s
        common.append(c)
    print("width",w,"excluded4",excluded,"local supports",sum(freq),
          "distinct spectra by size",list(map(len,reps)),flush=True)
    return reps,common

data = {6:local(6,True), 5:local(5,False)}

@lru_cache(None)
def minimal(w,h):
    reps,common = data[w]
    if common[h] in reps[h]:
        return (common[h],)
    keep = []
    for s in sorted(reps[h],key=int.bit_count):
        if not any((t & s) == t for t in keep):
            keep.append(s)
    return tuple(keep)

@lru_cache(maxsize=131072)
def add(a,b):
    if a.bit_count() < b.bit_count():
        a,b = b,a
    z = 0
    while b:
        bit = b & -b
        z |= a << (bit.bit_length()-1)
        b -= bit
    return z & CUT

def combine(seq):
    z = 1
    for s in seq:
        z = add(z,s)
    return z

checks = [0]*5
def search(slots,chosen=()):
    checks[len(chosen)] += 1
    common = [data[w][1][h] for w,h in slots]
    if combine([s for w,h,s in chosen]+common) >> L & 1:
        return None
    if not slots:
        return chosen
    i = min(range(len(slots)),key=lambda i:len(minimal(*slots[i])))
    w,h = slots[i]
    tail = slots[:i]+slots[i+1:]
    for s in minimal(w,h):
        miss = search(tail,chosen+((w,h,s),))
        if miss is not None:
            return miss
    return None

bad = None
buckets = passed = 0
for h5 in combinations_with_replacement(range(21),3):
    h6 = 52-sum(h5)
    if 0 <= h6 <= 23:
        buckets += 1
        slots = ((6,h6),)+tuple((5,h) for h in h5)
        miss = search(slots)
        if miss is None:
            passed += 1
        elif bad is None:
            bad = sorted(miss,key=lambda t:-t[0])
            off = 0
            masks = []
            for w,h,s in bad:
                bits = data[w][0][h][s]
                masks += [(4+t) << (off+i) for i in range(w) for t in range(4)
                          if bits >> (4*i+t) & 1]
                off += w
            print("first four-block miss",[(w,h) for w,h,s in bad],
                  "masks",masks,flush=True)
print("four-block size buckets up to permuting the five-site blocks",
      buckets,"all pass",passed,"with a restricted miss",buckets-passed)
print("nodes checked by depth",checks,"total threshold supports",comb(83,52))
```
