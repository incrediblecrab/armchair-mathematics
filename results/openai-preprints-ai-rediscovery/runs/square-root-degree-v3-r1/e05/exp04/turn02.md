```python
import numpy as np
import sympy as sp
from collections import Counter, defaultdict
from fractions import Fraction as F

def cubic5():
    masks = range(16)
    W = np.array([[(-1)**((u & x).bit_count()) for u in masks] for x in masks], dtype=np.int16)
    bits = (np.arange(65536, dtype=np.int32)[:, None] >> np.arange(16)) & 1
    v = (2*bits-1).astype(np.int16) @ W
    groups = defaultdict(list)
    for row in v[v[:,15] == 0]:
        groups[tuple(row[[7,11,13,14]])].append(row)
    proj = np.zeros((32,9), dtype=np.int32)
    for u in range(32):
        k = u.bit_count()
        if k <= 3:
            proj[u,k] = 1
            for i in range(5):
                if u >> i & 1:
                    proj[u,4+i] = 65**(k-1)
    profiles = Counter()
    for group in groups.values():
        t = np.array(group)
        for block in np.array_split(t, (len(t)+31)//32):
            a, b = block[:,None,:], t[None,:,:]
            w = np.concatenate((a+b,a-b),axis=2).reshape(-1,32)
            keep = (w[:,[u for u in range(32) if u.bit_count()==3]] != 0).any(1)
            for i in range(5):
                keep &= (w[:,[u for u in range(32) if u>>i&1]] != 0).any(1)
            w = w[keep]
            assert not (w % 8).any()
            p = (w//8) @ proj
            p[:,4:] = np.sort(abs(p[:,4:]),axis=1)
            rows, counts = np.unique(p,axis=0,return_counts=True)
            for row, count in zip(rows,counts):
                profiles[tuple(map(int,row))] += int(count)
    def unpack(x):
        a = (x+32)%65-32
        x = (x-a)//65
        b = (x+32)%65-32
        return (a,b,(x-b)//65)
    return {(r[:4],tuple(unpack(x) for x in r[4:])):c for r,c in profiles.items()}

data = cubic5()
print("five-relevant degree-three tables, profiles, means:",
      sum(data.values()), len(data), len({g for g,hs in data}),flush=True)
m = sp.Symbol("m")
def mul(i,j):
    q = [a*b for a in i for b in j]
    return min(q),max(q)
def val(p,i):
    a,b = F(0),F(0)
    for c in reversed(p):
        a,b = mul((a,b),i)
        a,b = a+c,b+c
    return a,b
def absolute(i):
    a,b = i
    return (0 if a<=0<=b else min(abs(a),abs(b)), max(abs(a),abs(b)))
def gain(hs,i):
    v = [absolute(val(h,i)) for h in hs]
    return tuple(sum(t)/F(4) for t in zip(*v))
def expr(p):
    return sum(c*m**k for k,c in enumerate(p))

cache = {}
counts = Counter()
best = None
upper = F(0)
for g,hs in data:
    for s,t in [(3,-1),(1,1),(-1,-1),(-3,1)]:
        key = g,s,t
        if key not in cache:
            z = expr(g)
            q = sp.Poly(16*s*z+t*z**3-128*m,m)
            assert not q.is_zero
            cache[key] = [(F(a),F(b)) for ((a,b),_) in q.intervals(
                eps=sp.Rational(1,2**36),inf=-1,sup=1) if not (a==b and abs(a)==1)]
        for i in cache[key]:
            z = tuple(x/4 for x in val(g,i))
            za = absolute(z)
            zz = (za[0]**2,za[1]**2)
            v = (-3 if abs(s)==3 else 1)
            B = tuple((3+x)/F(2) for x in mul((v,v),zz))
            lo,hi = mul(gain(hs,i),B)
            counts["below" if hi<3 else "above" if lo>3 else "unresolved"] += 1
            if best is None or lo>best[0]:
                best = (lo,g,hs,(s,t),i)
            upper = max(upper,hi)
print("five-input / oriented majority3 interior profile-root counts:",dict(counts))
print("absolute gain maximum bracket in millionths:",
      (best[0]*10**6).__floor__(),(upper*10**6).__ceil__())
print("lower witness: 4G, canonical 4-partials, 2H coefficients (linear,cubic), interval:",best[1:])
```
