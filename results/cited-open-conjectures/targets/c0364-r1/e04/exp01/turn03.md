```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
import numpy as np
import time

start = time.monotonic()
n = 7

def lr(a, b, v, cap=4, words=False):
    if sum(a)+sum(b) != sum(v) or any(t>s for t,s in zip(a,v)):
        return [] if words else 0
    cells = [(i,j) for i in range(len(v)) for j in range(v[i]-1,a[i]-1,-1)]
    idx = {c:k for k,c in enumerate(cells)}
    nbr = [(idx.get((i-1,j),-1),idx.get((i,j+1),-1),i) for i,j in cells]
    u, w, out = [0]*len(b), [0]*len(cells), []
    count = 0
    def rec(k):
        nonlocal count
        if k == len(w):
            count += 1
            if words: out.append(tuple(x+1 for x in w))
            return
        top,right,i = nbr[k]
        for x in range(w[top]+1 if top>=0 else 0,
                       1+min(i,len(b)-1,w[right] if right>=0 else len(b)-1)):
            if u[x]==b[x] or (x and u[x]==u[x-1]): continue
            u[x]+=1
            w[k]=x
            rec(k+1)
            u[x]-=1
            if cap is not None and count>=cap: return
    rec(0)
    return out if words else count

def part(g):
    return tuple(sum(g[i:]) for i in range(len(g)+1))

def triple(s):
    a,b,c = map(part,s)
    D,r = divmod(sum(a)+sum(b)+sum(c),n)
    return None if r else (a,b,tuple(D-x for x in c[::-1]))

def canon(s):
    return min(tuple(sorted(s)),tuple(sorted(x[::-1] for x in s)))

def orbit(s):
    return set(permutations(s)) | set(permutations(x[::-1] for x in s))

def cost(g):
    t = c = 0
    for v in g:
        t = 0 if v else t+1
        c += t
    return c

def horns():
    rows = []
    for r in range(1,n):
        ss = list(combinations(range(n),r))
        p = {I:tuple(x-j for j,x in reversed(list(enumerate(I)))) for I in ss}
        by = {}
        for K in ss: by.setdefault(sum(p[K]),[]).append(K)
        block = {I:tuple(n*sum(i<t for i in I)-r*t for t in range(1,n)) for I in ss}
        for I,J in combinations_with_replacement(ss,2):
            for K in by.get(sum(p[I])+sum(p[J]),[]):
                if lr(p[I],p[J],p[K],2)!=1: continue
                C = tuple(n-1-x for x in K[::-1])
                rows.append(block[I]+block[J]+block[C])
                rows.append(block[J]+block[I]+block[C])
    return np.array(sorted(set(rows)),dtype=np.int32)

def mask(s):
    return sum(x<<j for j,x in enumerate(sum(s,())))

def bits(arr):
    return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")

H = horns()
assert H.shape==(2042,18)
arms = list(product((0,1),repeat=6))
cases, faces = [], []
for s in combinations_with_replacement(arms,3):
    if canon(s)!=s: continue
    d = 15-sum(map(cost,s))
    if d>=10: faces.append((d,s))
    tr = triple(s)
    if tr is not None: cases.append((sum(map(sum,s)),s))
cases.sort()
print("Horn rows",len(H),"binary trace-compatible classes",len(cases),
      "all high-dimensional support patterns",sorted(Counter(d for d,s in faces).items()),
      flush=True)

# The padded rank-six seed is included explicitly. Every other binary seed
# is either retained or proved redundant by an exact feasible difference.
logtr = ((2,2,1,1,0,0,0),(3,2,1,1,0,0,0),(4,3,2,2,1,1,0))
def gaps(p): return tuple(x-y for x,y in zip(p,p[1:]))
a,b,v = logtr
logseed = canon((gaps(a),gaps(b),gaps(v)[::-1]))
assert lr(*logtr,None)==lr(*triple(logseed),None)==4
catalog, masks, slacks, seeds = [], [], [], []
def insert(s):
    catalog.append(s)
    for o in sorted(orbit(s)):
        h = H @ np.array(sum(o,()),dtype=np.int32)
        assert np.all(h>=0) and np.all(h%7==0)
        masks.append(mask(o))
        slacks.append((h//7).astype(np.int16))
        seeds.append(o)

insert(logseed)
reds = Counter()
for size,s in cases:
    if s==logseed: continue
    h = H @ np.array(sum(s,()),dtype=np.int32)
    if h.min()<0: continue
    assert np.all(h%7==0)
    h //= 7
    m = mask(s)
    if any((u & ~m)==0 and np.all(t<=h) for u,t in zip(masks,slacks)):
        reds["covered by retained seed"] += 1
        continue
    k = lr(*triple(s))
    if k==4: insert(s)
    else: reds["exact LR "+str(k)] += 1
print("retained verified four-tableau seeds: classes",len(catalog),"oriented",len(seeds),
      "other feasible classes",dict(reds),"seconds",round(time.monotonic()-start,2),
      flush=True)

T = np.stack(slacks)
width = T.max(axis=1)
assert np.all(width>0)
print("retained oriented seeds by maximum primitive Horn slack:",sorted(Counter(width.tolist()).items()))
allbits = (1<<len(seeds))-1
bygap = [bits(np.array([(u>>j)&1 for u in masks],dtype=bool)) for j in range(18)]
le1 = [bits(row) for row in (T.T<=1)]
maxw = int(width.max())
levels = {k:bits(width<=k) for k in range(1,maxw+1)}
def eligible(s):
    e = allbits
    for j,x in enumerate(sum(s,())):
        if not x: e &= ~bygap[j]
    return e

# Unbounded disjunctive test: let J be the Horn facets whose primitive
# slack at b is <K. Any eligible seed of width <=K works if its slacks
# on J are all <=1. Test every singleton J, then all pairs via the
# inclusion-minimal masks (superset masks cannot create new obstructions).
def depth(e):
    if not e: return 0
    masks1 = {a&e for a in le1}
    if 0 in masks1: return 1
    minimal = []
    for a in sorted(masks1,key=int.bit_count):
        if any((b&a)==b for b in minimal): continue
        if any(not (a&b) for b in minimal): return 2
        minimal.append(a)
    return 3

res = Counter()
unit = Counter()
bad = {}
full = None
for d,s in faces:
    e = eligible(s)
    tr = triple(s)
    if tr is not None:
        h = H @ np.array(sum(s,()),dtype=np.int32)
        if h.min()>=7:
            unit[d] += 1
            assert any((m&~mask(s))==0 and np.all(t<=h//7) for m,t in zip(masks,slacks))
    for k in range(2,maxw+1):
        p = depth(e & levels[k])
        res[d,k,p] += 1
        if p<2 and k==maxw and d not in bad:
            ee = e & levels[k]
            j = next((j for j,a in enumerate(le1) if not (a&ee)),None)
            bad[d] = (s,ee.bit_count(),j)
    if d==15: full = s
print("all Horn-strict, trace-compatible unit-gap representatives certified:",sorted(unit.items()))
print("Unbounded coverage by d,K: tuple = (#no eligible seed, #empty-J only,",
      "#all singleton J, #all singleton and pair J); last class may cover more.")
for d in range(10,16):
    print(d,[(k,tuple(res[d,k,p] for p in range(4))) for k in range(2,maxw+1)])
print("first singleton obstruction per dimension, if any:",bad)
if full is not None:
    for k in range(2,maxw+1):
        ee = eligible(full)&levels[k]
        if ee:
            worst,j = min(((ee&a).bit_count(),j) for j,a in enumerate(le1))
            print("full support K",k,"eligible",ee.bit_count(),"fewest seeds for one exceptional facet",
                  worst,"facet",j,"7L",H[j].tolist())
print("elapsed",round(time.monotonic()-start,2),flush=True)
```
