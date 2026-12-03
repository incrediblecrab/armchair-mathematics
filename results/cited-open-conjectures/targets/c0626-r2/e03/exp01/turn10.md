```python
from itertools import product, combinations
from functools import reduce
from operator import or_
from math import comb
from collections import Counter
import numpy as np

def projected(a, L):
    rows = []
    for s, t, u in product(range(min(18, L)+1), repeat=3):
        r = L-s-t-u
        if not 0 <= r <= 27 or (s+u)%8 or (t+u)%8:
            continue
        for c in range(max(0,r-18), min(9,r)+1):
            for b in range(max(0,r-c-9), min(9,r-c)+1):
                for d in range(max(0,s-9), min(9,s)+1):
                    for e in range(max(0,t-9), min(9,t)+1):
                        lo = max(0,u-9)
                        for g in range(lo+(-b-a*c-d-e-lo)%8, min(9,u)+1, 8):
                            rows.append((r-b-c,b,c,s-d,d,t-e,e,u-g,g))
    return np.array(rows, dtype=np.int16)

def indexed(seq):
    # Every update chooses or skips one indexed term; all entries fit in int64.
    assert comb(len(seq), len(seq)//2) < 2**63
    dp = np.zeros((25,8,8,8,2,2), dtype=np.int64)
    dp[0,0,0,0,0,0] = 1
    for g in seq:
        dp[1:] += np.roll(dp[:-1], g, axis=(1,2,3,4,5))
    return int(dp[8,0,0,0,0,0]), int(dp[24,0,0,0,0,0])

images = np.array([[(q&l).bit_count()%2 + 2*((q&m).bit_count()%2)
                    for q in range(32)] for l,m in product(range(32),repeat=2)])
fibers = np.array([[sum(1<<int(q) for q in np.flatnonzero(row==d))
                    for d in range(4)] for row in images], dtype=np.uint32)
unpack = [np.array([int(j in bits) for j in range(9)], dtype=np.int16)
          for k in range(10) for bits in combinations(range(9), k)]
byweight = [[v for v in unpack if int(v.sum()) == k] for k in range(10)]
pts0 = [(0,0,0),(1,0,0),None,(0,1,0),(1,1,0),(0,0,1),(1,0,1),(0,1,1),(1,1,1)]

for a in (2,3,4):
    pts = pts0.copy()
    pts[2] = (a,0,0)
    R = np.vstack([projected(a,8),projected(a,24)])
    qid = (R[:,[2,4,6,7,8]]%2) @ (1<<np.arange(5))
    bit = np.left_shift(np.uint32(1), qid.astype(np.uint32))
    # If an all-even row fits in the heavy counts, the base tags do not matter.
    ev = R[(qid==0) & (R.max(axis=1)<=7)]
    assert np.all(ev%2==0)
    reach = np.zeros((4,)*9, dtype=bool)
    reach[tuple((ev//2).T)] = True
    for j in range(9):
        np.maximum.accumulate(reach,axis=j,out=reach)

    stats = Counter()
    survivor = None
    for u in np.argwhere(~reach):
        n = 2*int(u.sum())
        if n>45 or n+9<44:
            continue
        for H in (44,45):
            e = 47-H
            if not 0<=H-n<=9:
                continue
            for odd in byweight[H-n]:
                h = 2*u + odd
                if not h[2]:
                    continue
                fits = R<=h
                can = np.bitwise_or.reduce(bit[np.all(fits,axis=1)],initial=np.uint32(0))
                viable = np.flatnonzero((fibers[:,0]&can)==0)
                if not len(viable):
                    continue
                stats['heavy profiles'] += 1
                for i in range(9):
                    if h[i]==0 or h[i]+e>9:
                        continue
                    # GL(2,2) normalizes any two distinct nonzero differences to 1,2.
                    extras = (1,2) if e==2 else (1,2,3)
                    other = np.all(fits[:,np.arange(9)!=i],axis=1)
                    allowed = np.zeros(4,dtype=np.uint32)
                    for k in range(e+1):
                        for subset in combinations(extras,k):
                            d = 0
                            for t in subset:
                                d ^= t
                            keep = other & (R[:,i]>=k) & (R[:,i]<=k+h[i])
                            allowed[d] |= np.bitwise_or.reduce(bit[keep],initial=np.uint32(0))
                    stats['exceptional-site choices'] += 1
                    stats['exact label tests'] += len(viable)
                    fails = viable[np.all((fibers[viable]&allowed)==0,axis=1)]
                    stats['avoiding labels'] += len(fails)
                    if len(fails) and survivor is None:
                        b = int(fails[0])
                        base = [0]*9
                        for j,site in enumerate((2,4,6,7,8)):
                            base[site] = int(images[b,1<<j])
                        seq = []
                        piles = []
                        for j,p in enumerate(pts):
                            tags = [base[j]]*int(h[j])+([base[j]^d for d in extras] if i==j else [])
                            piles.append(tuple(tags.count(t) for t in range(4)))
                            seq.extend(p+(t&1,t>>1) for t in tags)
                        survivor = (piles,indexed(seq))
    print("a",a,"exceptional site:",dict(stats),"candidate",survivor,flush=True)

    b = 1-a%2
    origin = (b,0,0,0,0)
    seq = ([origin]*24 + [(a,0,0,0,0)]*7 + [(b,1,0,0,0)]*7
           + [(b,0,1,0,0)]*7 + [(b,0,0,1,0),(b,0,0,0,1)])
    print("sharp control, base x =",b,"(N8,N24) at 47 and 46:",indexed(seq),indexed(seq[1:]),flush=True)
```
