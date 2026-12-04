```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from math import comb, isqrt
import time
import numpy as np

# Six exchangeable coordinates, ten unrestricted. For each outside assignment y,
# retain the restrictions of its seven occupancy signs:
# t(y) = (1/2) sum_x f(x,y) chi_[6](x),
# v(y) = (1/2) sum_x f(x,y) chi_[5](x).
# Degree <= 7 makes t affine and v quadratic. Oddness makes t odd, hence
# homogeneous linear in outside signs. Every mixed two-bit difference of
# v must be constant across the other eight outside bits.
start = time.monotonic()
goal = isqrt(7*65536**2)+1
w = np.array([comb(6,h) for h in range(7)], dtype=np.int64)
h = np.arange(7)
alt = (-1)**h
def C(n,j):
    return comb(n,j) if 0 <= j <= n else 0
wv = alt*np.array([C(5,i)-C(5,i-1) for i in h])
fib = {}
for fs in product((-1,1), repeat=7):
    f = np.array(fs)
    nt = int((w*alt)@f)
    nv = int(wv@f)
    assert nt%2 == nv%2 == 0
    # The unnormalized singleton score on this fiber at outside weight j
    # is intercept - 2*j*mass.
    fib.setdefault(nt//2,[]).append((nv//2,int((w*(16-2*h))@f),int(w@f)))
fib = {t:np.array(records,dtype=np.int64) for t,records in fib.items()}
allowed = set(fib)
best = np.full((11,65),-2000000,dtype=np.int64)
for t,r in fib.items():
    best[:,t+32] = (r[:,1]-2*np.arange(11)[:,None]*r[:,2]).max(axis=1)
Y = {n:np.array(list(product((0,1),repeat=n)),dtype=np.int64) for n in (8,10)}
J = {n:Y[n].sum(axis=1) for n in Y}

# d_i is the absolute change of t when coordinate i is flipped. Its maximum
# is m=sum d_i/2, and all values m-subset_sum(d) must be attainable.
def unsigned():
    for m in sorted(v for v in allowed if v>=0):
        mask = sum(1 << (m-v) for v in allowed if -m<=v<=m)
        steps = sorted(m-v for v in allowed if -m<=v<m)
        def rec(ds,subs,left):
            if left==0:
                yield ds
                return
            if len(ds)==10: return
            for d in steps:
                if d>left: break
                if ds and d<ds[-1]: continue
                new = subs<<d
                if new & ~mask: continue
                yield from rec(ds+(d,),subs|new,left-d)
        yield from rec((),1,2*m)

def oriented(ds):
    runs = list(Counter(ds).items())
    for neg in product(*(range(n+1) for d,n in runs)):
        yield tuple(sorted([a for (d,n),b in zip(runs,neg) for a in [-d]*b+[d]*(n-b)]
                           +[0]*(10-len(ds))))

rawmax = -2000000
live = []
stats = Counter()
for ds in unsigned():
    stats["unsigned"]+=1
    for a in oriented(ds):
        stats["signed"]+=1
        t = sum(a)//2-Y[10]@a
        score = int(best[J[10],32+t].sum())
        rawmax = max(rawmax,score)
        if score>=goal: live.append((score,a))
print("threshold",goal,"six-bit affine-fiber maximum",rawmax,"/ 65536",
      "layouts",dict(stats),"passing",len(live),flush=True)

@lru_cache(maxsize=2048)
def table(b,c,t):
    # Choose the four 6-fibers independently subject only to their required
    # t's. For each possible common second difference q of v, compute the
    # exact maximum score over these four fibers, for every base layer j.
    R = [fib[s] for s in (t,t-b,t-c,t-b-c)]
    inds = np.ix_(*(np.arange(len(r)) for r in R))
    def field(i,k): return R[i][:,k][inds[i]]
    q = (128+field(0,0)-field(1,0)-field(2,0)+field(3,0)).ravel()
    assert q.min()>=0 and q.max()<=256
    intercept = sum(field(i,1)-2*j*field(i,2) for i,j in enumerate((0,1,1,2)))
    mass = sum(field(i,2) for i in range(4))
    z = np.full((9,257),-2000000,dtype=np.int64)
    for j in range(9): np.maximum.at(z[j],q,(intercept-2*j*mass).ravel())
    return z

def pairbound(a,b,c):
    other = list(a)
    other.remove(b); other.remove(c)
    t = sum(a)//2-Y[8]@other
    counts = np.bincount(65*J[8]+t+32,minlength=9*65)
    v = np.zeros(257,dtype=np.int64)
    for code in np.flatnonzero(counts):
        j,s = divmod(int(code),65)
        v += counts[code]*table(b,c,s-32)[j]
    return int(v.max())

checked = dead = 0
remaining = []
max_after = -2000000
for ub,a in sorted(live,reverse=True):
    if time.monotonic()-start>242: break
    pairs = sorted(set(combinations(a,2)),key=lambda p:(-max(map(abs,p)),p[0]==p[1],p))
    for b,c in pairs:
        ub = min(ub,pairbound(a,b,c))
        if ub<goal: break
    checked+=1
    max_after=max(max_after,ub)
    if ub>=goal: remaining.append((ub,a))
    else: dead+=1
print("mixed-second-difference screening: checked",checked,"excluded",dead,
      "unprocessed",len(live)-checked,"surviving",len(remaining))
print("largest upper bound among processed layouts (stop a layout once excluded)",max_after)
print("largest survivors",sorted(remaining,reverse=True)[:12])
```
