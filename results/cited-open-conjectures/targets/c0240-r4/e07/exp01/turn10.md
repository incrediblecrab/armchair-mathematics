```python
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb, isqrt
from random import Random
import numpy as np

# Test the same neighborhood score for nine-point complements in prime order.
# If some displacement occurs >=6 times, scale it to 1: D has <=3 runs.
# For p>162 the six selected edges form a forest. Their five difference
# rows can start a basis of the triple-sum relations. Every maximal minor
# is bounded by 6*3^(r-5)<=162 (r<=8), so a nonzero pivot survives mod p.
# Rational lifting and ordered XOR columns then apply as in the research log.
# For the low-overlap case, audit every possible small overlap histogram.

def anchor_bound(d, shifts, k):
    shifts = sorted(shifts, reverse=True)
    pairs = sum(j for j in shifts if j >= k)//2
    upper = 1+d+pairs
    for s in range(3,d+1):
        if comb(s,2) > pairs:
            continue
        ways = [comb(j,s) for j in shifts if j>=s]
        upper += min([comb(d,s)] +
                     [sum(ways[e:])//(k-1-e) for e in range(k-1)])
    return k*upper-4*(k-1)

for invol in (0,2,4,6,8):
    counts, worst, example = Counter(), -1, None
    for a,b,c in product(range(13),range(10),range(8)):
        if 2*(3*a+4*b+5*c)+invol>72:
            continue
        other = [3]*(2*a)+[4]*(2*b)+[5]*(2*c)
        shifts = other+([invol] if invol else [])
        # At least one non-antipodal pair, or the family has far fewer
        # than 512 holes. Thus k <= the largest non-involution overlap.
        value = max([anchor_bound(9,shifts,k)
                     for k in range(3,max(other,default=2)+1)],default=0)
        counts["histograms"] += 1
        counts["not excluded"] += value>512
        if value>worst:
            worst,example = value,(a,b,c)
    print("non-involution peak <=5: involution,counts,largest bound,(#3,#4,#5) "
          "on one side of zero:",invol,dict(counts),worst,example,flush=True)

@lru_cache(None)
def needs_columns(code):
    shifts = [j for j in range(3,10) for _ in range((code>>(5*(j-3)))&31)]
    return any(anchor_bound(9,shifts,k)>512 for k in range(3,max(shifts,default=2)+1))

def bits(x):
    while x:
        z = x & -x
        yield z.bit_length()-1
        x ^= z

def rot(x,t,n):
    return ((x<<t)|(x>>(n-t)))&((1<<n)-1)

def orbit(n,D):
    pts = list(bits(D))
    images = set()
    for a in range(1,n):  # n is prime
        V = [a*x%n for x in pts]
        A = sum(1<<x for x in V)
        images.update(rot(A,(-x)%n,n) for x in V)
    return images

FULL = (1<<512)-1
swaps = [(1<<j,FULL//((1<<(1<<j))+1)) for j in range(9)]
def shift(span,v):
    for j in bits(v):
        k,low = swaps[j]
        span = ((span&low)<<k)|((span>>k)&low)
    return span

def local(n,D):
    pts = list(bits(D))
    K = sorted({(x-y)%n for x in pts for y in pts})
    ks = set(K)
    traces = sorted({tuple(sorted(y for x in pts if (y:=(x+t)%n) in ks))
                     for t in range(n)}-{()})
    at = {x:[i for i,T in enumerate(traces) if x in T] for x in K}
    order = K.copy()
    rng = Random(n+(D<<8))
    for trial in range(1,257):
        if trial>1:
            rng.shuffle(order)
        span,cols = [1]*len(traces),{}
        for x in order:
            bad = 1
            for i in at[x]:
                bad |= span[i]
            free = FULL^bad
            if not free:
                break
            if trial>1:
                k = rng.randrange(512)
                free = ((free>>k)<<k) or free
            v = (free&-free).bit_length()-1
            cols[x] = v
            for i in at[x]:
                span[i] |= shift(span[i],v)
        else:
            checks = 0
            for t in range(n):
                sums = [0]
                for x in pts:
                    y = (x+t)%n
                    if y in ks:
                        sums += [z^cols[y] for z in sums]
                assert len(set(sums))==len(sums)
                checks += len(sums)-1
            return trial,checks,sorted(cols.items())
    return 0,0,[]

def parts(s,cap,k):
    if not s:
        yield ()
    elif k:
        for j in range(min(s,cap),0,-1):
            for tail in parts(s-j,j,k-1):
                yield (j,)+tail

ii,jj = np.triu_indices(9,1)
digit = np.array([0,0,0]+[1<<(5*j) for j in range(7)],dtype=np.int64)
total = Counter()
missed = []
hardest = None
for p in range(11,163,2):
    if any(p%v==0 for v in range(2,isqrt(p)+1)):
        continue
    seen = set()
    stats = Counter()
    for pat in parts(9,9,3):
        length = len(pat)
        for base in range(0,p**(length-1),4096):
            ids = np.arange(base,min(base+4096,p**(length-1)),dtype=np.int64)
            starts = [np.zeros(len(ids),dtype=np.int16)]
            for _ in pat[1:]:
                starts.append((ids%p).astype(np.int16))
                ids //= p
            keep = np.ones(len(ids),dtype=bool)
            for i in range(1,length):
                if pat[i]==pat[i-1]:
                    keep &= starts[i]>starts[i-1]
            X = np.column_stack([(s[keep]+j)%p for v,s in zip(pat,starts)
                                 for j in range(v)])
            diff = np.abs(X[:,ii]-X[:,jj])
            w = p//2+1
            groups = np.minimum(diff,p-diff) + w*np.arange(len(X))[:,None]
            cnt = np.bincount(groups.ravel(),minlength=w*len(X)).reshape(-1,w)
            keep = (cnt[:,0]==0)&(cnt[:,1]==9-length)
            X,cnt = X[keep],cnt[keep]
            codes = 2*digit[cnt].sum(axis=1)
            stats["parameters"] += len(X)
            for c in np.unique(codes):
                if not needs_columns(int(c)):
                    continue
                rows = X[codes==c]
                stats["past count bound"] += len(rows)
                for row in rows:
                    D = sum(1<<int(x) for x in row)
                    if D in seen:
                        continue
                    O = orbit(p,D)
                    assert not (O & seen) and p*len(O)%9==0
                    seen.update(O)
                    t,checks,cols = local(p,D)
                    if not t:
                        missed.append((p,list(bits(D))))
                        continue
                    stats["certified classes"] += 1
                    stats["certified labelled D"] += p*len(O)//9
                    stats["nonempty subset XOR checks"] += checks
                    if hardest is None or t>hardest[0]:
                        hardest = t,p,list(bits(D)),cols,checks
    total.update(stats)
    if p in (13,41,83,127,157):
        print("prime census through",p,dict(total),"unresolved",missed,flush=True)
print("nine-point prime complement totals",dict(total),"unresolved",missed,
      "hardest certificate (attempt,p,D,columns,checks)",hardest,flush=True)
```
