```python
from itertools import combinations, product
from functools import reduce
from operator import and_
from fractions import Fraction
from collections import Counter
import numpy as np

V = tuple(range(7))
L = tuple((i, (i+1)%7, (i+3)%7) for i in V)
pairs = tuple(combinations(V, 2))
pc = np.array([x.bit_count() for x in range(65536)], dtype=np.int32)

def rot(x, t, n):
    return ((x << t) & ((1 << n)-1)) | (x >> (n-t))

def cert(n, D, t):
    A = [rot(D,s,n) for s in t]
    def f(I):
        return 1 << reduce(and_, (A[j] for j in I)).bit_count()
    blocks = [[f(I) for I in L], [f(set(V)-set(q)) for q in pairs],
              [f(set(V)-{j}) for j in V], [f(V)]]
    N = sum(c*sum(b) for c,b in zip((1,-1,3,-6),blocks))
    C = [reduce(and_, (A[j] for j in I)) for I in L]
    count2 = sum((-1)**(r+1) * (1 << reduce(and_, sub).bit_count())
                 for r in range(1,8) for sub in combinations(C,r))
    assert count2 == N
    runs = [(i, next(h for h in range(1,n+1) if not (D >> ((i+h)%n))&1))
            for i in range(n) if (D >> i)&1 and not (D >> ((i-1)%n))&1]
    return dict(n=n,D_runs_start_length=runs,t=t,terms=blocks,N=N,target=1<<D.bit_count())

seed = cert(7,81,V)
assert seed["N"] == seed["target"] == 8
print("seed",seed,flush=True)

# Enumerate all equality patterns of the seven translates. For a minimal
# branch I using r distinct translates, charge it 2^(-r). If the maximum
# total charge is at most 1, any counterexample without a common witness
# needs either a pair losing at most one point of D, or a triple losing
# at most two. This filter has no restriction on the ambient group order.
def partitions(t=(0,)):
    if len(t)==7:
        yield t
    else:
        for x in range(max(t)+2):
            yield from partitions(t+(x,))

hist = Counter()
examples = {}
for t in partitions():
    images = {frozenset(t[i] for i in line) for line in L}
    minimal = {a for a in images if not any(b < a for b in images)}
    k = len(set(t))
    if set.intersection(*(set(a) for a in minimal)):
        hist[k,"star"] += 1
        continue
    assert all(2 <= len(a) <= 3 for a in minimal)
    weight8 = sum(1 << (3-len(a)) for a in minimal)
    hist[k,weight8] += 1
    examples[k,weight8] = (t, sorted(tuple(sorted(a)) for a in minimal))
assert sum(hist.values()) == 877
for k in range(1,8):
    h = {q:v for (j,q),v in hist.items() if j==k}
    print("effective k",k,"partition counts by 8*charge (or star)",h,flush=True)
maxcharge = max(q for _,q in hist if q!="star")
print("max non-star charge:",Fraction(maxcharge,8),
      "attainer:",next(v for (k,q),v in examples.items() if q==maxcharge),flush=True)

# Independent finite check of the geometric filter at every prime <= 97.
# For prime n every nonzero displacement is a unit. If a pair or triple
# loses <= 2, scale one displacement to 1: D then has <= 2 cyclic runs.
# The one-run case is an affine interval, already covered by the paper.
# Normalize the start of one of two runs to 0; the four positive cyclic
# lengths specify all remaining D. Only d>=4 is needed for Vosper:
# |B+T|=|B|+|T|-1 <= n-2 for |T| in {2,3} forces B to be an affine interval.
def primes_to(m):
    return [p for p in range(5,m+1) if all(p%q for q in range(2,1+int(p**0.5)))]

prime_shapes = prime_bad = 0
for n in primes_to(97):
    full = (1<<n)-1
    # After scaling, D\rot(D,1) consists of the two start points. A third
    # translate gives loss <=2 iff it contains the other d-2 points.
    aps = set()
    for d in range(4,n-1):
        for s in range(1,n):
            x = sum(1 << (j*s % n) for j in range(d))
            for i in range(n):
                y = rot(x,i,n)
                if (y & 1) and not (y >> (n-1)):
                    aps.add(y)
    for a,g,b in combinations(range(1,n),3):
        D = ((1<<a)-1) | (((1<<(b-g))-1)<<g)
        if not 4 <= D.bit_count() <= n-2 or D in aps:
            continue
        prime_shapes += 1
        core = D & rot(D,1,n)
        # s with core subset D+s must map any fixed core point into D.
        anchor = (core & -core).bit_length()-1
        poss = rot(sum(1 << ((-j)%n) for j in range(n) if D & (1<<j)),
                   anchor,n) & ~3
        while poss:
            bit = poss & -poss
            s = bit.bit_length()-1
            if (core & ~rot(D,s,n)) == 0:
                prime_bad += 1
                print("unexpected prime critical triple",n,D,(0,1,s),flush=True)
                raise AssertionError
            poss -= bit
print("prime two-run non-AP shapes checked through 97:",prime_shapes,
      "critical triples:",prime_bad,flush=True)

# Expand the unequal-block census: every width in {1,2,3,4}, every prefix
# length from zero to the block width. Normalize widths by cyclic rotation.
def size(x):
    return pc[x & 65535] + pc[x >> 16]

q5, q6 = tuple(combinations(V,5)), tuple(combinations(V,6))
def f(a,I):
    x = a[I[0]]
    for j in I[1:]:
        x = x & a[j]
    return 1 << size(x)

counts = Counter()
best = None
for w in product(range(1,5), repeat=7):
    if any(w[j:]+w[:j] < w for j in range(1,7)):
        continue
    n, starts, ds = 0, [], np.array([0],dtype=np.int64)
    for width in w:
        starts.append(n)
        suffixes = np.array([((1<<width)-(1<<h))<<n for h in range(width+1)])
        ds = (ds[:,None] | suffixes).ravel()
        n += width
    d = size(ds)
    ds = ds[(d>=3) & (n-d>=4)]
    counts["width_necklaces"] += 1
    counts["tested"] += len(ds)
    for lo in range(0,len(ds),8192):
        D = ds[lo:lo+8192]
        target = 1 << size(D)
        A = [rot(D,s,n) for s in starts]
        line = np.stack([f(A,I) for I in L])
        # Union bound, subtracting the empty complement counted seven times.
        ub = line.sum(axis=0) - 6
        keep = (8*line.max(axis=0) > target) & (ub*8 >= 7*target)
        if not np.any(keep):
            continue
        counts["unpruned"] += int(keep.sum())
        A = [x[keep] for x in A]
        D,target = D[keep],target[keep]
        N = (line[:,keep].sum(axis=0) - sum(f(A,I) for I in q5)
             + 3*sum(f(A,I) for I in q6) - 6*f(A,V))
        wins = np.flatnonzero(N > target)
        if len(wins):
            j = wins[0]
            c = cert(n,int(D[j]),tuple(starts))
            assert c["N"] == N[j] > c["target"]
            print("COUNTEREXAMPLE",w,c,flush=True)
            raise SystemExit
        distinct = np.all(np.diff(np.sort(np.stack(A),axis=0),axis=0)!=0,axis=0)
        counts["ties"] += int(np.count_nonzero(N == target))
        counts["distinct_ties"] += int(np.count_nonzero(distinct & (N == target)))
        ix = np.flatnonzero(distinct & (N < target) & (8*N >= 7*target))
        counts["distinct_strict_at_least_7/8"] += len(ix)
        if len(ix):
            j = ix[np.argmax(N[ix] << (n-size(D[ix])))]
            ratio = Fraction(int(N[j]),int(target[j]))
            if best is None or ratio > best[0]:
                best = (ratio,w,cert(n,int(D[j]),tuple(starts)))
print("widths 1..4",dict(counts),"best strict distinct at least 7/8",best,flush=True)
```
