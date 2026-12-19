```python
from math import comb, isqrt
from itertools import product, groupby
from time import monotonic
import numpy as np

n, d = 8279, 8276
def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def ranges(m):
    return [(g[0], g[-1]) for _, grp in groupby(enumerate(bits(m)), lambda z: z[1]-z[0])
            if (g := [v for _, v in grp])]

q, p = 2069, 4139
assert all(map(prime, (q, p, 8273, 8269, 8263, 4133, 4129)))
assert d == 4*q and n-1 == 2*p
for a, s in [(4, q), (2, p)]:
    rows = [w for w in product((0, 1), repeat=a+1)
            if sum((-1)**i * comb(a, i)*v for i, v in enumerate(w)) % s == 0]
    assert rows == [(0,)*(a+1), (1,)*(a+1)]

# Normalize F(0)=0, then propagate homogeneous p- and q-rows.
Z = {0}
rows = [{i*s+t for i in range(a+1)} for a,s,h in [(4,q,4),(2,p,2)] for t in range(h)]
for _ in range(len(rows)):
    for row in rows:
        if Z & row:
            Z |= row
assert set(range(4)) | set(range(d,n+1)) <= Z

for s in (8273,8269,8263):
    r = d-s
    assert prime(r) and 2**r < s and 2 < r
    for t in range(4):
        assert t in Z and s+r+t in Z
        Z.update((s+t,r+t))
s = 8263
roots = [t for t in range(n-s+1) if t in Z and s+t in Z]
assert len(roots) >= 13
# The four exact 13th differences make B a polynomial of degree <=12.
for t in range(n-s+1):
    if t in Z or s+t in Z:
        Z.update((t,s+t))
assert all(t in Z and n-t in Z for t in range(17))

s = 4133
assert d == 2*s+10 and 2**9 < s
assert all(t in Z and 2*s+t in Z for t in range(14))
assert all((-1)**j*comb(12,j) % 13 == 1 for j in range(13))
assert 4139 in Z
Z.update(range(s,s+14))
print("B roots", roots, "initial forced-zero ranges", ranges(sum(1<<k for k in Z)), flush=True)

# Exact coefficients of (S-1)^d, shared by all four shifted equations.
c = [1]
for j in range(d):
    c.append(-c[-1]*(d-j)//(j+1))
assert c[-1] == 1
U = ((1<<(n+1))-1) ^ sum(1<<k for k in Z)
bands = {}
for s in range(isqrt(d)+1,d+1):
    if prime(s):
        a,r = divmod(d,s)
        band = (1<<(r+4))-1
        m = 0
        for i in range(a+1):
            m |= band << (i*s)
        bands[s] = m

def subset_keys(cols,s,sign):
    v = np.zeros((1<<len(cols),4), dtype=np.int32)
    for i,col in enumerate(cols):
        h = 1<<i
        v[h:2*h] = v[:h]+col
    v = (sign*v) % s
    key = np.zeros(len(v), dtype=np.int64)
    for t in range(4):
        key = key*s+v[:,t]
    return key

def join(s, m, detail=False):
    pos = list(bits(m))
    cols = np.array([[c[k-t] % s if 0 <= k-t <= d else 0 for t in range(4)]
                     for k in pos], dtype=np.int32)
    assert np.all(np.any(cols != 0,axis=1))
    h = len(pos)//2
    L,R = subset_keys(cols[:h],s,1), subset_keys(cols[h:],s,-1)
    x,xc = np.unique(L,return_counts=True)
    y,yc = np.unique(R,return_counts=True)
    common,ix,iy = np.intersect1d(x,y,assume_unique=True,return_indices=True)
    count = int(xc[ix] @ yc[iy])
    assert count >= 1
    li = np.flatnonzero(np.isin(L,common,kind="sort"))
    ri = np.flatnonzero(np.isin(R,common,kind="sort"))
    if detail and count <= 100:
        matches = []
        for i in li:
            for j in ri[R[ri] == L[i]]:
                mask = int(i) | (int(j)<<h)
                matches.append([pos[b] for b in bits(mask)])
        print("4129 matching supports on the three bands:",matches,flush=True)
    survive = int(np.bitwise_or.reduce(li)) | (int(np.bitwise_or.reduce(ri))<<h)
    return sum(1<<pos[b] for b in bits(survive)),count

m = U & bands[4129]
assert m.bit_count()==18
v,count = join(4129,m,True)
U &= ~(m ^ v)
print("4129:", m.bit_count(),"bits,",count,"matches,",v.bit_count(),"possibly occupied",flush=True)

# Project only forced zeros. Even when a join has multiple matches this
# keeps a superset of every branch, never a chosen representative.
seen = {4129:m}
steps = []
start = monotonic()
cap = 36
while monotonic()-start < 240:
    choices = []
    for s,band in bands.items():
        m = U & band
        if m and m != seen.get(s):
            h = m.bit_count()
            if h <= cap:
                choices.append((h,-s,m))
    if not choices:
        break
    h,ns,m = min(choices)
    s = -ns
    seen[s] = m
    v,count = join(s,m)
    if v != m:
        U &= ~(m ^ v)
        steps.append((s,h,count,h-v.bit_count()))
print("productive joins after 4129 (prime, input bits, matches, new zeros):",steps)
print("remaining bit count",U.bit_count(),"remaining ranges",ranges(U))
print("smallest unprocessed joins",
      sorted(((U & b).bit_count(),s) for s,b in bands.items()
             if U & b and U & b != seen.get(s))[:20])
```
