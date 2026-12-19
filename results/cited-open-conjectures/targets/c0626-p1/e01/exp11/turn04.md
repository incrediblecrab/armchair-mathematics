```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter, defaultdict
from functools import lru_cache
from math import factorial, prod, comb
import numpy as np

def coefficients(caps):
    a = [1]
    for c in caps:
        a = [sum(a[max(0,j-c):j+1]) for j in range(len(a)+c)]
    return a

def classes(low, length):
    # Three high vertices; low includes the zero vertex.
    ways = coefficients([2]*low)
    ecount = comb(3+low, 2)
    resways = coefficients([2]*ecount)
    for p in combinations_with_replacement(product(range(3),range(2*low+1)),3):
        t = sum(u+c for u,c in p)
        r = length - 3*t
        if 0 <= r < len(resways):
            orbit = 6//prod(factorial(n) for n in Counter(p).values())
            yield p,r,orbit*prod(ways[c] for u,c in p)*resways[r]

# Independent of the number of low vertices: high-low triples of the
# same high vertex are interchangeable in the group. For fixed numbers
# a_i of high-high triples, all allowed b_i are an arithmetic progression.
def liftable(p,s):
    k,*d = s
    u,c = zip(*p)
    for a in product(*(range(v+1) for v in u)):
        h = sum(a)
        if h > k:
            continue
        lo = tuple((d[i]-h+a[i])%3 for i in range(3))
        if any(v>w for v,w in zip(lo,c)):
            continue
        need = k-h-sum(lo)
        if 0 <= need <= sum(3*((w-v)//3) for v,w in zip(lo,c)) and need%3==0:
            return True
    return False

E = list(combinations(range(6),2))
P3 = [3**i for i in range(15)]
I = [i for i,(a,b) in enumerate(E) if b!=5 and (a,b)!=(0,1)]
stars = [E.index((a,5)) for a in range(5)]
seeds = defaultdict(list)
for z in product(range(3),repeat=9):
    x = [0]*15
    for i,n in zip(I,z):
        x[i] = n
    x[0] = -sum(z)%3
    d = [0]*6
    for (a,b),n in zip(E,x):
        d[a] += n
        d[b] += n
    for a,i in enumerate(stars):
        n = -d[a]%3
        x[i] = n
        d[a] += n
        d[5] += n
    assert all(t%3==0 for t in d) and sum(x)%3==0
    s = (12-sum(x)//3,*((-v//3)%3 for v in d[:3]))
    seeds[s].append(sum(t*v for t,v in zip(P3,x)))
assert sum(map(len,seeds.values()))==3**9
signatures = sorted(seeds)
indices = [np.array(seeds[s],dtype=np.int32) for s in signatures]

# A complete ternary dominance transform replaces the budgeted SAT test:
# good[z] iff the base-three capacity vector z dominates a usable seed.
wt = np.array([0],dtype=np.int8)
for _ in range(15):
    wt = np.concatenate((wt,wt+1,wt+2))
good = np.empty(3**15,dtype=np.bool_)
def max_uncovered(mask):
    good.fill(False)
    for i,ix in enumerate(indices):
        if mask>>i & 1:
            good[ix] = True
    for stride in P3:
        t = good.reshape(-1,3,stride)
        t[:,1,:] |= t[:,0,:]
        t[:,2,:] |= t[:,1,:]
    return int(np.max(wt,where=~good,initial=-1))

empty = (12,0,0,0)
stats = defaultdict(Counter)
todo = []
for p,r,w in classes(3,64):
    if liftable(p,empty):
        stats[r]['whole triples'] += w
    else:
        mask = sum(1<<j for j,s in enumerate(signatures) if liftable(p,s))
        todo.append((r,mask.bit_count(),mask,p,w))
cache = []
unresolved = []
checks = 0
for r,_,mask,p,w in sorted(todo):
    if any(h<r and sub&mask==sub for sub,h in cache):
        stats[r]['with residual'] += w
        continue
    h = max_uncovered(mask)
    checks += 1
    cache.append((mask,h))
    if h<r:
        stats[r]['with residual'] += w
    else:
        bad_ix = np.flatnonzero((~good)&(wt==r))
        rv = tuple((int(bad_ix[0])//v)%3 for v in P3)
        unresolved.append((p,r,w,len(bad_ix),rv))
        stats[r]['unresolved class weight'] += w

total = coefficients([8 if a<3 else 2 for a,b in E])[64]
assert sum(sum(row.values()) for row in stats.values())==total
print("K6 exact dominance transforms",checks,"nontriple classes",len(todo))
print("K6 labelled totals",dict(sum(stats.values(),Counter())),"out of",total)
print("K6 unresolved classes",len(unresolved),unresolved[:5],flush=True)

# Exact indexed N_36 on the extremal example with just seven feasible
# degree demands. All intermediate counts are bounded by C(64,32)<2^63.
m = (8,8,0,0,8,8,0,0,8,8,8,8,0,0,0)
dp = np.zeros((37,9,9,9,3,3),dtype=np.int64)
dp[(0,)*6] = 1
seen = 0
for (a,b),n in zip(E,m):
    axes = tuple(i+1 for i in (a,b) if i<5)
    for _ in range(n):
        seen += 1
        k = min(seen,36)
        dp[1:k+1] += np.roll(dp[:k],(1,)*len(axes),axis=axes)
assert int(dp[36].sum())==comb(64,36)
print("K6 tight extreme: exact indexed N36 =",int(dp[(36,0,0,0,0,0)]))

# Second pass: add one order-three generator. G=C9^3+C3^3, D=31,
# k=4, so length 66 and target 36. Count the whole-triple filter on
# *all* multiplicity tables before spending time on the remaining ones.
out = Counter()
cc = Counter()
risk = Counter()
for p,r,w in classes(4,66):
    tag = 'whole-triple witness' if liftable(p,empty) else 'needs residual'
    out[tag] += w
    cc[tag] += 1
    if tag=='needs residual':
        risk[r] += 1
assert sum(out.values())==coefficients([8]*15+[2]*6)[66]
print("K7 (three high, four low incl zero) class counts",dict(cc))
print("K7 labelled totals",dict(out))
print("K7 remaining classes by residual length",sorted(risk.items()))
```
