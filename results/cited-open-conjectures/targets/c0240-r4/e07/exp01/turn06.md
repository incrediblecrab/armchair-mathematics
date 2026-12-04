```python
from collections import Counter
from itertools import combinations
from math import comb, gcd, prod
from random import Random
from time import monotonic
import numpy as np

# Test the neighborhood score for EVERY seven-point complement, including
# composite orders. By the compression identity it suffices to bound the
# maximum family of compatible holes by 128.
#
# A strict winner can be downward closed and needs >=3 distinct block
# witnesses for every hole. Without a pair hole it has <=1+|D-D|<=44 holes.
# If every nonzero overlap is <=3, a pair anchors <=3 blocks, each with
# <=1+7+21+7 eligible holes. If ONLY the involution has overlap >=4, no
# four-hole is eligible. Each eligible triple needs at least one other
# non-involution block meeting the given block in three points, so there
# are <=floor((42-4)/3)=12 eligible triples per block. A non-antipodal
# pair anchors <=3 blocks and gives <=3*(1+7+21+12)=123. If all pair holes
# are antipodal, a pair anchors <=6 blocks with <=1+7+3 holes apiece.
#
# Otherwise preserve four edges of a displacement of order >=3. Their
# incidence rows contain at most one directed cycle, whose flow has nonzero
# coefficient sum; hence the three row differences are independent. Using
# the ordered-gap polytope of turn 5, a positive-gap vertex gives a model
# of order <=4*3^3=108. Its equalities preserve that displacement and its
# order is still >=3: among four edges, if the model displacement became
# an involution, vertex distinctness could allow this only when the four
# original edges form a matching, which needs eight distinct labels.
# Every compatible family injects into a compatible model family: the map
# on D-D preserves a common block for each pair and is injective within it.
# Thus counting bounds as well as local XOR certificates transfer.

def rot(v,t,n):
    return ((v << t) | (v >> (n-t))) & ((1 << n)-1)

def points(v):
    while v:
        z = v & -v
        yield z.bit_length()-1
        v ^= z

def orbit0(n,D):
    pts = list(points(D))
    out = set()
    for a in range(1,n):
        if gcd(n,a)==1:
            V = [(a*x)%n for x in pts]
            M = sum(1 << x for x in V)
            out.update(rot(M,(-x)%n,n) for x in V)
    return out

def parts(rem,cap,length=3):
    if not rem:
        yield ()
    elif length:
        for a in range(min(cap,rem),0,-1):
            for tail in parts(rem-a,a,length-1):
                yield (a,)+tail

# Histogram digit j-3 is the number of nonzero shifts with overlap j.
# Digits fit in base 16 since the sum of nonzero overlap sizes is 42.
def needs_certificate(code):
    overlaps = [j for j in range(7,2,-1)
                for _ in range((code >> (4*(j-3))) & 15)]
    for k in range(3,max(overlaps,default=2)+1):
        # Anchor of minimum witness count k, chosen to have >=2 points.
        pairs = sum(j for j in overlaps if j >= k)//2
        ub = 1+7+pairs
        for ell in range(3,8):
            # Each eligible ell-set has >=k-1 other block witnesses. Even
            # after dropping the e largest overlaps it has >=k-1-e.
            ways = [comb(j,ell) for j in overlaps if j>=ell]
            cap = min([comb(7,ell)] +
                      [sum(ways[e:])//(k-1-e) for e in range(k-1)])
            if comb(ell,2)>pairs:
                cap = 0
            ub += cap
        if k*ub - 4*(k-1) > 128:
            return True
    return False

def local(n,D):
    pts = list(points(D))
    K = sorted({(x-y)%n for x in pts for y in pts})
    ks = set(K)
    blocks = [tuple((x+t)%n for x in pts if (x+t)%n in ks) for t in range(n)]
    traces = sorted({tuple(sorted(T)) for T in blocks if T})
    at = {x:[i for i,T in enumerate(traces) if x in T] for x in K}
    rng = Random((D << 8)+n)
    order = K.copy()
    for trial in range(1,129):
        if trial>1:
            rng.shuffle(order)
        span = [{0} for _ in traces]
        cols = {}
        for x in order:
            bad = set().union(*(span[i] for i in at[x]))
            k = 1 if trial==1 else rng.randrange(1,128)
            v = next(((k+j)%128 for j in range(128) if (k+j)%128 not in bad),None)
            if v is None:
                break
            cols[x] = v
            for i in at[x]:
                span[i].update([s^v for s in span[i]])
        else:
            for T in blocks:
                basis = {}
                for x in T:
                    v = cols[x]
                    while v and v.bit_length() in basis:
                        v ^= basis[v.bit_length()]
                    assert v
                    basis[v.bit_length()] = v
            return trial,sorted(cols.items())
    return 0,[]

i0,i1 = np.triu_indices(7,1)
digit = np.array([0,0,0,1,16,256,4096,65536],dtype=np.int64)
memo = {}

def census(n):
    stats = Counter()
    seen, missed, small = set(), [], set()
    hardest = None
    for g in range(1,n):
        if n%g or (h:=n//g)<3:
            continue
        # A unit takes the selected displacement to g. There are at most
        # three open runs along +g, in addition to zero or more full cycles.
        for f in range(7//h+1):
            for pat in parts(7-f*h,h-1):
                lengths = [h]*f+list(pat)
                radices = [1]+[g]*(max(0,f-1))+[n]*(len(lengths)-max(1,f))
                assert len(radices)==len(lengths)
                for base in range(0,prod(radices),4096):
                    ids = np.arange(base,min(base+4096,prod(radices)),dtype=np.int64)
                    starts = []
                    for r in radices:
                        starts.append((ids%r).astype(np.int16))
                        ids //= r
                    keep = np.ones(len(ids),dtype=bool)
                    for i in range(1,len(lengths)):
                        if lengths[i]==lengths[i-1]:
                            keep &= starts[i]>starts[i-1]
                    if not keep.any():
                        continue
                    X = np.column_stack([(s[keep]+j*g)%n
                                         for l,s in zip(lengths,starts) for j in range(l)])
                    dif = np.abs(X[:,i0]-X[:,i1])
                    dif = np.minimum(dif,n-dif)
                    width = n//2+1
                    groups = dif + np.arange(len(X),dtype=np.int64)[:,None]*width
                    cnt = np.bincount(groups.ravel(),minlength=len(X)*width).reshape(-1,width)
                    keep = (cnt[:,0]==0) & (cnt[:,g]==7-len(pat))
                    if not keep.any():
                        continue
                    X,cnt = X[keep],cnt[keep]
                    if n%2==0:
                        cnt[:,-1] *= 2
                    codes = 2*digit[cnt].sum(axis=1)
                    if n%2==0:
                        codes -= digit[cnt[:,-1]]
                    stats["normalized parametrizations"] += len(X)
                    if n<=14:
                        small.update(sum(1 << int(x) for x in row) for row in X)
                    for code in np.unique(codes):
                        c = int(code)
                        if c not in memo:
                            memo[c] = needs_certificate(c)
                        if not memo[c]:
                            continue
                        rows = X[codes==c]
                        stats["parametrizations past count bound"] += len(rows)
                        for row in rows:
                            D = sum(1 << int(x) for x in row)
                            if D in seen:
                                continue
                            orbit = orbit0(n,D)
                            assert not (orbit & seen) and n*len(orbit)%7==0
                            seen.update(orbit)
                            trial,cols = local(n,D)
                            stats["XOR classes attempted"] += 1
                            if not trial:
                                missed.append(list(points(D)))
                            else:
                                stats["XOR classes certified"] += 1
                                stats["XOR labelled D certified"] += n*len(orbit)//7
                                if hardest is None or trial>hardest[0]:
                                    hardest = trial,list(points(D)),cols
    if n<=14:
        actual = set()
        for pts in combinations(range(n),7):
            D = sum(1 << x for x in pts)
            if any(2*t%n and (D & rot(D,t,n)).bit_count()>=4 for t in range(1,n)):
                actual.add(D)
        covered = set()
        for D in small:
            if D not in covered:
                covered.update(rot(M,t,n) for M in orbit0(n,D) for t in range(n))
        assert actual==covered
    return stats,missed,hardest

start = monotonic()
total = Counter()
for n in range(7,109):
    stats,missed,hardest = census(n)
    total.update(stats)
    print("n",n,dict(stats),"unresolved",missed,"max attempts",
          hardest[0] if hardest else 0,flush=True)
    if n in (48,84,108):
        print("sample",n,hardest,flush=True)
    if monotonic()-start>235:
        break
print("complete orders 7 through",n,"total",dict(total),flush=True)
```
