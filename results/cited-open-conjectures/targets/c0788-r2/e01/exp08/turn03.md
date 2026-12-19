```python
from itertools import product
from functools import lru_cache

# Seek occupancy certificates independent of ALL eight starts. For two
# rank-two runs, cardinalities adding to >p^2 suffice, in any relative basis.
# For a rank-one run, fill its line and project the other run modulo that line.
def experiment(p):
    lens = ((p-1)//2, (p+1)//2)
    patterns = set()
    for c,d in product(*[sorted({L//2,(L+1)//2}) for L in lens]):
        base = [c]*4+[d]*4
        delta = 2*p-sum(base)
        assert abs(delta)==2
        changes = [(i,i) for i in range(8)] + [(i,4+i) for i in range(4)]
        for i,j in changes:
            k = base.copy()
            k[i] += delta//2
            k[j] += delta//2
            if any(not 0<=z<=lens[h//4] for h,z in enumerate(k)):
                continue
            assert sum(k)==2*p
            lab = 0
            for h,z in enumerate(k):
                if z%2: lab ^= h%4
            assert not lab
            w = tuple(min(p-1,z*(lens[h//4]-z)) for h,z in enumerate(k))
            patterns.add((w[:4],w[4:]))
    patterns = sorted(patterns)

    mask = (1<<(p*p))-1
    xm = [mask//((1<<p)-1)*((1<<(p-x))-1) for x in range(p)]
    def shift(D,x,y):
        if x:
            a = xm[x]
            D = ((D&a)<<x) | ((D&(mask^a))>>(p-x))
        s = p*y
        return ((D<<s)&mask) | (D>>(p*p-s))
    def sums(b,w):
        D = 1
        for (u,v),z in zip(b,w):
            h = 1
            while z:
                step = min(h,z)
                D |= shift(D,step*u%p,step*v%p)
                h += step
                z -= step
            if D==mask: break
        return D

    # Unique GL(2,p) representatives for ordered rank-2 zero-sum step tuples.
    # Normalize b0 and the first b_i independent of b0 to the standard basis.
    B = []
    for x,y in product(range(p),repeat=2):
        t = ((1,0),(0,1),(x,y),((-1-x)%p,(-1-y)%p))
        if (0,0) not in t: B.append(t)
    for x in range(1,p):
        B.append(((1,0),(x,0),(0,1),((-1-x)%p,p-1)))
    assert len(set(B))==len(B)==p*p+p-3

    lines = [(1,i) for i in range(p)]+[(0,1)]
    cosets = [[sum(1<<(p*y+x) for x,y in product(range(p),repeat=2)
                   if (u*y-v*x)%p==h) for h in range(p)] for u,v in lines]
    @lru_cache(None)
    def profile(D):
        return (D.bit_count(),
                sum(1<<j for j,cc in enumerate(cosets) if all(D&C for C in cc)))
    full_lines = (1<<(p+1))-1
    profiles = []
    missed_mixed = []
    for side in range(2):
        ws = sorted({pair[side] for pair in patterns})
        arr = []
        miss = []
        for b in B:
            prof = {w:profile(sums(b,w)) for w in ws}
            arr.append(tuple(prof[pair[side]][0] for pair in patterns))
            covered = 0
            for pair in patterns:
                # Any nonzero step generates the other run's line. Adding a
                # segment of width z grows a proper nonempty set by >=z,
                # capped at p, by repeated one-step extensions.
                if sum(pair[1-side])>=p-1:
                    covered |= prof[pair[side]][1]
                if prof[pair[side]][0]==p*p:
                    covered = full_lines
            for j,line in enumerate(lines):
                if not (covered>>j)&1: miss.append((b,line))
        profiles.append(arr)
        missed_mixed.append(miss)

    # Deduplicate cardinality profiles but count all ordered representatives.
    from collections import Counter
    A,C = map(Counter,profiles)
    missed_both = sum(na*nc for a,na in A.items() for c,nc in C.items()
                      if all(x+y<=p*p for x,y in zip(a,c)))
    distinct_lines_ok = any(min(sum(w),sum(z))>=p-1 for w,z in patterns)
    print("p",p,"width patterns",len(patterns),"rank2 reps/run",len(B),
          "distinct rank1 lines certified",distinct_lines_ok,
          "rank2/rank1 misses (rank2 short,long)",tuple(map(len,missed_mixed)),
          "out of",len(B)*(p+1),"each; rank2/rank2 inconclusive",missed_both,
          "out of",len(B)**2,flush=True)
    for i,miss in enumerate(missed_mixed):
        if miss: print("  first unresolved rank2 side,steps,other line",i,*miss[0])

for p in (3,5,7,11,13,17,19):
    experiment(p)
```
