```python
from itertools import product
from functools import lru_cache
from math import comb
import numpy as np

# Turn 2's surviving affine representatives, not independently fixed orientations.
cases = [
    ((3,5,5,8), [[7],[31],[31],[255,2019]], 4),
    ((3,5,6,7), [[7],[31],[63],[127,2017]], 16),
    ((3,6,6,6), [[7],[63],[63],[63]], 32),
    ((4,4,5,8), [[15],[15],[31],[255,2019]], 2),
    ((4,4,6,7), [[15],[15],[63],[127,2017]], 8),
    ((4,5,5,7), [[15,39],[31],[31,47],[127,239,1087,1507,1509,1513,2017]], 43),
    ((4,5,6,6), [[15,39],[31,47],[63],[63,111,1505,1512]], 48),
    ((5,5,5,6), [[31],[31,47],[31,47,103,107,1069,1132,1252],
                  [63,111,231,235,1071,1086,1134,1253,1254,1257,1258,1265,1505,1512]], 818),
]
F = (1 << 25)-1
cols = [sum(1 << p for p in range(25) if p%5 < 5-x) for x in range(5)]
def points(m):
    while m:
        h = m & -m
        yield h.bit_length()-1
        m ^= h

def shift(m,t):
    x,y = t%5, 5*(t//5)
    z = ((m & cols[x]) << x) | ((m & (F^cols[x])) >> (5-x))
    return ((z << y) & F) | (z >> (25-y))

gl = [[(a*(p%5)+b*(p//5))%5 + 5*((c*(p%5)+d*(p//5))%5) for p in range(25)]
      for a,b,c,d in product(range(5),repeat=4) if (a*d-b*c)%5]
@lru_cache(None)
def orientations(m):
    ims = {sum(1 << g[p] for p in points(m)) for g in gl}
    ans = tuple(sorted({min(shift(z,t) for t in range(25)) for z in ims}))
    assert ans[0] == m
    return ans

@lru_cache(None)
def sums(m):
    dp = [1]
    for p in points(m):
        dp.append(0)
        for j in range(len(dp)-1,0,-1):
            dp[j] |= shift(dp[j-1],p)
    return tuple(dp)

lines = [[sum(1 << (x+5*y) for x,y in product(range(5),repeat=2) if (a*x+b*y)%5==r)
          for r in range(5)] for a,b in [(0,1)]+[(1,s) for s in range(5)]]
@lru_cache(None)
def widths(m):
    return [sum(bool(m & l) for l in ls) for ls in lines]

@lru_cache(maxsize=150000)
def plus(a,b):
    if a.bit_count()+b.bit_count()>25:
        return F
    if a.bit_count()>b.bit_count():
        a,b = b,a
    out = 0
    for p in points(a):
        out |= shift(b,p)
    return out

# All 25^3 relative placements, with t0=0. Global translation changes a
# ten-term sum by zero. Each bit below encodes the needed *untranslated* sum.
idx = np.arange(25**3,dtype=np.int32)
T = (idx//625, (idx//25)%25, idx%25)
@lru_cache(None)
def targetbits(j):
    x = (-sum(k*(t%5) for k,t in zip(j[1:],T)))%5
    y = (-sum(k*(t//5) for k,t in zip(j[1:],T)))%5
    return np.uint32(1) << (x+5*y).astype(np.uint32)

def lift(shapes,tt):
    out = []
    for i,(m,t) in enumerate(zip(shapes,tt)):
        for p in points(shift(m,t)):
            x,y = p%5,p//5
            out.append((x+5*((i%2-x)%2), y+5*((i//2-y)%2)))
    return sorted(out)

def D10(A):
    assert len(set(A)) == len(A)
    d = np.zeros((11,10,10),dtype=np.int64)
    d[0,0,0] = 1
    for i,(x,y) in enumerate(A,1):
        for j in range(min(i,10),0,-1):
            d[j] += np.roll(d[j-1],(x,y),axis=(0,1))
    assert int(d[10].sum()) == comb(len(A),10)
    return int(d[10,0,0])

B = list(product(range(10),range(2)))
print("direct DP controls: two rows / plus (0,2):",D10(B),D10(B+[(0,2)]))
assert (D10(B),D10(B+[(0,2)])) == (0,45)

splits = [(0,1,2,3),(0,2,1,3),(0,3,1,2)]
totals = np.zeros(5,dtype=np.int64)
for p,rows,expected in cases:
    js = [j for j in product(*(range(k+1) for k in p))
          if sum(j)==10 and len({k%2 for k in j})==1]
    J = np.array(js).T

    @lru_cache(None)
    def data(i,m):
        sq = sums(m)
        selected = [sq[k] for k in J[i]]
        return (np.array([s.bit_count() for s in selected],dtype=np.int16),
                np.array([widths(s) for s in selected],dtype=np.int16))

    nshape = pairkill = fullkill = placementkill = tested = 0
    for ms in product(*rows):
        if any(p[i]==p[i+1] and ms[i]>ms[i+1] for i in range(3)):
            continue
        need = sum(data(i,m)[0] for i,m in enumerate(ms))>=28
        if np.any(need & (sum(data(i,m)[1].min(axis=1) for i,m in enumerate(ms))>=8)):
            continue
        anchor = max(range(4),key=lambda i:len(orientations(ms[i])))
        opts = [(m,) if i==anchor else orientations(m) for i,m in enumerate(ms)]
        for os in product(*opts):
            if np.any(need & ((sum(data(i,m)[1] for i,m in enumerate(os))).min(axis=1)>=8)):
                continue
            nshape += 1
            sq = [sums(m) for m in os]
            sides = []
            forced = False
            for j in js:
                s = [v[k] for v,k in zip(sq,j)]
                for h,(a,b,c,d) in enumerate(splits):
                    left,right = plus(s[a],s[b]),plus(s[c],s[d])
                    if left.bit_count()+right.bit_count()>25:
                        forced = True
                        break
                    if h==0:
                        sides.append((j,left,right))
                if forced:
                    break
            if forced:
                pairkill += 1
                continue
            masks = [(j,plus(left,right)) for j,left,right in sides]
            if any(z==F for j,z in masks):
                fullkill += 1
                continue
            alive = np.ones(25**3,dtype=bool)
            tested += len(alive)
            for j,z in sorted(masks,key=lambda jz:-jz[1].bit_count()):
                alive &= (targetbits(j) & np.uint32(z)) == 0
                if not alive.any():
                    break
            if alive.any():
                w = int(np.flatnonzero(alive)[0])
                tt = (0,)+tuple(int(t[w]) for t in T)
                A = lift(os,tt)
                nzero = D10(A)
                assert len(A)==21 and nzero==0
                print("COUNTEREXAMPLE:",p,"oriented masks:",os,"translations:",tt,
                      "coordinates mod 10:",A,"independent D10(0):",nzero,flush=True)
                raise SystemExit
            placementkill += 1
    assert nshape == expected == pairkill+fullkill+placementkill
    result = (nshape,pairkill,fullkill,placementkill,tested)
    totals += result
    print(p,"shapes / pair-cardinality kills / additional full-sumset kills /",
          "relative-placement kills / offsets covered explicitly:",result,flush=True)
    data.cache_clear()
print("TOTAL:",tuple(map(int,totals)),"remaining size profiles: []",flush=True)
```
