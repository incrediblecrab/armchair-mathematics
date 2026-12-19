```python
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from math import gcd, comb
from fractions import Fraction as F
import numpy as np

exec(compile(Path("n57_elliptic_sieve.py").read_text(), "quartet_helper", "exec"))

def mask(s):
    return sum(1 << i for i in s)

def shape(s):
    j = s[0]
    a,b,c = (i-j for i in s[1:])
    h = gcd(gcd(a,b),c)
    return (a//h,b//h,c//h), h

def mirror(S):
    a,b,c = S
    return c-b,c-a,c

@lru_cache(None)
def impossible(S):
    return slopes(*S) == ()

# Restart from all five-subsets, WITHOUT using the earlier short-window,
# affine-pattern or equal-sum results. First use only quartets admitting
# no nonconstant rational square progression in either direction.
def blocks(n,k):
    return tuple(s for s in combinations(range(n),k)
                 if not any(impossible(shape(v)[0]) for v in combinations(s,4)))

for n in (11,12):
    print("length",n,"raw five-blocks",comb(n,5),
          "after pure quartet exclusions",len(blocks(n,5)),
          "raw six-blocks",comb(n,6),"after",len(blocks(n,6)),flush=True)

parts = []
for t in range(7):
    f = mask((t,t+25,t+50))
    u,v = (tuple(range((t+k)%5,57,5)) for k in (-1,1))
    A,B = ([mask(w[i] for i in s) for s in blocks(len(w),5)] for w in (u,v))
    parts.append(np.array([f|a|b for a in A for b in B],dtype=np.uint64))

print("after independent compressed blocks:",list(map(len,parts)),flush=True)
ms = np.concatenate(parts)
def bitmap(bs):
    return int.from_bytes(np.packbits(bs,bitorder="little").tobytes(),"little")
ix = [bitmap((ms & np.uint64(1<<j))!=0) for j in range(57)]
full = (1<<len(ms))-1
def counts(m):
    out=[]
    for p in parts:
        out.append((m&((1<<len(p))-1)).bit_count())
        m >>= len(p)
    return out

hits_by_shape = {}
finite_by_shape = {}
max_finite = 0
for c in range(3,57):
    for a,b in combinations(range(1,c),2):
        if gcd(gcd(a,b),c)!=1: continue
        S=(a,b,c)
        rs=slopes(*S)
        if rs is None: continue
        kills=0
        for h in range(1,56//c+1):
            for j in range(57-h*c):
                m=ix[j]&ix[j+h*a]&ix[j+h*b]&ix[j+h*c]
                if not m: continue
                for R in rs:
                    if R<=0: continue
                    r=R/h
                    hits=tuple(i for i in range(57) if sq(1+(i-j)*r))
                    max_finite=max(max_finite,len(hits))
                    if len(hits)>=13:
                        q=r.numerator*r.denominator
                        A=r.denominator**2-j*q
                        print("CERTIFIED WIN",A,q,hits,flush=True)
                        raise SystemExit
                kills |= m
        if kills:
            assert impossible(S)==impossible(mirror(S))
            group = hits_by_shape if not rs else finite_by_shape
            key = min(S,mirror(S))
            group[key] = group.get(key,0)|kills

def union(vals):
    m=0
    for v in vals: m|=v
    return m

live=full
for label,group in (
    ("symmetric impossible quartets",{s:m for s,m in hits_by_shape.items() if s==mirror(s)}),
    ("all impossible quartets",hits_by_shape),
    ("finite-slope quartets",finite_by_shape)):
    live &= ~union(group.values())
    print(label,"shape orbits",len(group),"remaining by t",counts(live),
          "total",live.bit_count(),flush=True)
print("greatest hit count over positive finite slopes at compatible placements:",max_finite)

# Compact reproducible cover, in addition to the pure compressed-block exclusions.
remaining=full
pool={**hits_by_shape,**finite_by_shape}
selected=[]
while remaining:
    s=max(pool,key=lambda k:(remaining&pool[k]).bit_count())
    cut=(remaining&pool[s]).bit_count()
    if not cut: break
    remaining &= ~pool.pop(s)
    selected.append((s,cut,"pure" if s in hits_by_shape else "finite"))
print("greedy shape cover:",selected)
print("uncovered by cover:",counts(remaining))
print("pure compressed shape orbits through span 11:",
      sorted({min(S,mirror(S)) for c in range(3,12)
              for a,b in combinations(range(1,c),2)
              if gcd(gcd(a,b),c)==1 and impossible(S:=(a,b,c))}))
```
