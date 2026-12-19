```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb, gcd, prod
from random import Random
from time import monotonic
import numpy as np

# Test the same neighborhood deficit for d=|H\B|=8. Its optimum is
# 2^b*alpha-2^m, so proving alpha=256 rules out every template at once.
#
# A strict winner needs a pair hole and >=3 distinct witnesses per hole.
# Suppose every non-involution displacement has multiplicity <=4.
# If the involution has multiplicity 8, D is periodic and a non-antipodal
# pair has <=4/2=2 distinct witnesses. If only antipodal pairs occur,
# there are <=1+57+28 holes, since all active points lie in a translate
# of D-D. Otherwise the minimum witness count k is 3 or 4. The involution
# has multiplicity at most 6 and every other overlap is <=4. No five-hole
# can have three witnesses. Within one block there are <=35 eligible
# triples for k=3, <=23 for k=4: the sum of C(overlap,3) is <=20+50.
# Dropping the largest overlap leaves <=12 four-set incidences if that
# overlap is 6, and the all-overlaps-<=4 case is smaller after division
# by k-1. Thus the respective four-hole caps are 12 and 6. The k anchor
# blocks cover <=3*(9+28+35+12)-8 or <=4*(9+28+23+6)-12, both <=256.
#
# Otherwise five edges of one displacement of order >=3 have at most
# one cycle, so their four row differences are independent. In the
# ordered-gap vertex reduction, the determinant is <=5*3^(7-4)=135.
# The model displacement cannot become an involution: five edges on
# eight distinct labels cannot be a matching. Thus only orders <=135
# and shapes with <=3 open runs along a non-involution need testing.

def bits(v):
    while v:
        z = v & -v
        yield z.bit_length()-1
        v ^= z

def rot(v,t,n):
    return ((v << t) | (v >> (n-t))) & ((1 << n)-1)

def orbit0(n,D,units):
    pts = list(bits(D))
    out = set()
    for a in units:
        V = [(a*x)%n for x in pts]
        mask = sum(1 << x for x in V)
        out.update(rot(mask,(-x)%n,n) for x in V)
    return out

@lru_cache(None)
def parts(rem,cap,k=3):
    if not rem:
        return [()]
    if not k:
        return []
    return [(v,)+tail for v in range(min(cap,rem),0,-1)
            for tail in parts(rem-v,v,k-1)]

@lru_cache(None)
def need(code):
    overlaps = [j for j in range(8,2,-1)
                for _ in range((code >> (5*(j-3))) & 31)]
    for k in range(3,max(overlaps,default=2)+1):
        pairs = sum(j for j in overlaps if j>=k)//2
        upper = 9+pairs
        for ell in range(3,9):
            if comb(ell,2)>pairs:
                continue
            ways = [comb(j,ell) for j in overlaps if j>=ell]
            upper += min([comb(8,ell)] +
                         [sum(ways[e:])//(k-1-e) for e in range(k-1)])
        if k*upper-4*(k-1)>256:
            return True
    return False

U = (1 << 256)-1
swaps = [(1 << j,U//((1 << (1 << j))+1)) for j in range(8)]
def shifted(span,v):
    for j in bits(v):
        k,low = swaps[j]
        span = ((span & low) << k) | ((span >> k) & low)
    return span

def local(n,D):
    pts = list(bits(D))
    K = sorted({(x-y)%n for x in pts for y in pts})
    ks = set(K)
    traces = sorted({tuple(sorted(y for x in pts if (y := (x+t)%n) in ks))
                     for t in range(n)}-{()})
    at = {x:[i for i,T in enumerate(traces) if x in T] for x in K}
    order = K.copy()
    rng = Random(256*D+n)
    for trial in range(1,257):
        if trial>1:
            rng.shuffle(order)
        span = [1]*len(traces)
        cols = {}
        for x in order:
            bad = 1
            for i in at[x]:
                bad |= span[i]
            free = U ^ bad
            if not free:
                break
            if trial>1:
                k = rng.randrange(256)
                free = ((free >> k) << k) or free
            v = (free & -free).bit_length()-1
            cols[x] = v
            for i in at[x]:
                span[i] |= shifted(span[i],v)
        else:
            for t in range(n):
                basis = {}
                for x in pts:
                    y = (x+t)%n
                    if y not in ks:
                        continue
                    v = cols[y]
                    while v and v.bit_length() in basis:
                        v ^= basis[v.bit_length()]
                    assert v
                    basis[v.bit_length()] = v
            return trial,sorted(cols.items())
    return 0,[]

ii,jj = np.triu_indices(8,1)
digit = np.array([0,0,0,1,32,1024,32768,1048576,33554432],dtype=np.int64)
class Budget(Exception):
    pass

def census(n,deadline):
    stats = Counter()
    seen, missed, small = set(), [], set()
    units = [a for a in range(1,n) if gcd(n,a)==1]
    hard = None
    for g in range(1,n):
        if n%g or (h:=n//g)<3:
            continue
        for f in range(8//h+1):
            for runs in parts(8-f*h,h-1):
                lengths = (h,)*f+runs
                rad = [1]+[g]*max(0,f-1)+[n]*(len(lengths)-max(1,f))
                if f and runs:
                    # Translation by g fixes every full cycle. Among the
                    # longest open runs choose one of least residue mod g,
                    # and translate its start into [0,g).
                    rad[f] = g
                end = prod(rad)
                for base in range(0,end,8192):
                    if monotonic()>deadline:
                        raise Budget
                    ids = np.arange(base,min(base+8192,end),dtype=np.int64)
                    s = []
                    for r in rad:
                        s.append((ids%r).astype(np.int16))
                        ids //= r
                    keep = np.ones(len(ids),dtype=bool)
                    for j in range(1,len(s)):
                        if lengths[j]==lengths[j-1]:
                            keep &= s[j]>s[j-1]
                    if not keep.any():
                        continue
                    X = np.column_stack([(v[keep]+j*g)%n
                                         for v,k in zip(s,lengths) for j in range(k)])
                    delta = np.abs(X[:,ii]-X[:,jj])
                    w = n//2+1
                    groups = np.minimum(delta,n-delta)+w*np.arange(len(X))[:,None]
                    cnt = np.bincount(groups.ravel(),minlength=w*len(X)).reshape(-1,w)
                    keep = (cnt[:,0]==0) & (cnt[:,g]==8-len(runs))
                    X,cnt = X[keep],cnt[keep]
                    if n%2==0:
                        cnt[:,-1] *= 2
                    codes = 2*digit[cnt].sum(axis=1)
                    if n%2==0:
                        codes -= digit[cnt[:,-1]]
                    stats["parameters"] += len(X)
                    if n<=15:
                        small.update(sum(1 << int(x) for x in row) for row in X)
                    for code in np.unique(codes):
                        if not need(int(code)):
                            continue
                        rows = X[codes==code]
                        stats["past counting bound"] += len(rows)
                        for row in rows:
                            D = sum(1 << int(x) for x in row)
                            if D in seen:
                                continue
                            orbit = orbit0(n,D,units)
                            assert not orbit & seen and n*len(orbit)%8==0
                            seen.update(orbit)
                            trial, cols = local(n,D)
                            if not trial:
                                missed.append(list(bits(D)))
                                continue
                            stats["XOR classes"] += 1
                            stats["XOR labelled D"] += n*len(orbit)//8
                            if hard is None or trial>hard[0]:
                                hard = trial,n,list(bits(D)),cols
    if n<=15:
        actual = set()
        for pts in combinations(range(n),8):
            D = sum(1 << x for x in pts)
            if any(2*t%n and (D & rot(D,t,n)).bit_count()>=5 for t in range(1,n)):
                actual.add(D)
        covered = set()
        for D in small:
            if D not in covered:
                covered.update(rot(M,t,n) for M in orbit0(n,D,units) for t in range(n))
        assert actual==covered
    return stats,missed,hard

deadline = monotonic()+255
total = Counter()
unresolved = []
hardest = None
last = 7
for n in range(8,136):
    try:
        stats,missed,hard = census(n,deadline)
    except Budget:
        break
    total.update(stats)
    unresolved.extend((n,D) for D in missed)
    if hard and (hardest is None or hard[0]>hardest[0]):
        hardest = hard
    last = n
    if missed or n%10==0:
        print("through",n,dict(total),"unresolved this order",missed,flush=True)
print("complete orders 8 through",last,"totals",dict(total),
      "unresolved",unresolved,"rebuildable hardest certificate",hardest,flush=True)
```
