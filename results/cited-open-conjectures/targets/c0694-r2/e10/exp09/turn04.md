```python
from itertools import accumulate, combinations, product
from functools import lru_cache
from collections import Counter, defaultdict
from math import factorial

# Test the whole table family through its C5 quotient. A fiber pinning
# 15 ordinary labels and the unordered marker slots is a Young coset.
def parts(n, cap):
    if not n:
        yield ()
    for k in range(min(n, cap), 0, -1):
        for p in parts(n-k, k):
            yield (k,) + p
def ps(p):
    return tuple(accumulate(p+(0,)*(36-len(p))))
shape=(19,2)+(1,)*15
dom=[p for p in parts(36,36) if all(x>=y for x,y in zip(ps(p),ps(shape)))]
ct=lambda p: sum(k*(k-1)//2-i*k for i,k in enumerate(p))
print("15-pin Young shape:",shape,"constituents:",len(dom),
      "min/max content:",min(map(ct,dom)),max(map(ct,dom)))
assert all(map(ct,dom))
print("necessary counts on each ordinary pin fiber: per state",factorial(19)//630,
      "per C5 value",factorial(19)//5)

# Fix the four smallest labels outside a consecutive core of 30,
# K of them on its right. Core digit D_j ranges independently over
# 0..j-1; the actual digit of label j+4 is K+D_j.
# A window is bad if BOTH its mass and first moment vanish at zeta_5.
# For two bad windows distance delta apart, their deleted and added
# strips must have the same color counts, since both masses vanish.
# Any absent color leaves its ABSOLUTE index sum unchanged, whereas
# first-moment balance requires that sum to increase by delta*j/5.
for delta in range(1,5):
    counts=Counter(tuple(t.count(c) for c in range(5))
                   for t in product(range(5),repeat=delta))
    assert all(0 in typ for typ in counts)
    print("offset gap",delta,"equal-count ordered strip pairs",
          sum(m*m for m in counts.values()),"all miss a color")
# At length 5 even one bad window is impossible.
assert all(len({sum(i for i,x in enumerate(t) if x==c) for c in range(5)})==5
           for t in __import__("itertools").permutations(range(5)))
ranks=(5,10,15,20,25)
# Each of the last four ranks can forbid at most one K. Enumerate
# all possible bad-offset certificates (5 represents no bad offset).
choices=Counter(5-len(set(t)-{5}) for t in product(range(6),repeat=4))
print("available shifts K by number of abstract obstruction patterns:",sorted(choices.items()))
assert min(choices)>=1

# Construct a tight instance: the four ranks really can forbid four
# distinct shifts. Find equal-size, equal-sum color classes exactly.
def magic(j):
    k=j//5
    target=j*(j-1)//10
    sets=defaultdict(list)
    for s in combinations(range(j),k):
        if sum(s)==target:
            m=sum(1<<x for x in s)
            for x in s:
                sets[x].append(m)
    @lru_cache(None)
    def cover(mask):
        if not mask:
            return ()
        i=(mask&-mask).bit_length()-1
        for m in sets[i]:
            if mask&m==m:
                t=cover(mask^m)
                if t is not None:
                    return (m,)+t
        return None
    sol=cover((1<<j)-1)
    assert sol and len(sol)==5
    return [next(c for c,m in enumerate(sol) if (m>>i)&1) for i in range(j)]
def moments(t):
    return ([t.count(c) for c in range(5)],
            [sum(i for i,x in enumerate(t) if x==c) for c in range(5)])
flat=lambda x: len(set(x))==1
A={i:[d%5 for d in range(i)] for i in range(1,35)}
for K,j in enumerate(ranks[1:]):
    row=A[j+4]
    row[K:K+j]=magic(j)
bad={}
for j in ranks:
    row=A[j+4]
    bad[j]=[K for K in range(5) if all(flat(x) for x in moments(row[K:K+j]))]
print("tight C5 table: actual bad shifts per core rank:",bad)
good=[K for K in range(5) if all(K not in b for b in bad.values())]
assert good==[4]

# On the good shift, pin largest core label last (D_30=0). If a
# rank's mass vanishes use weight D_j; expand D_j as a sum of
# pairwise position comparisons, costing at most two pins per rank.
# Each other factor has nonzero mass because its length is not 0 mod 5.
K=good[0]
hist=[1,0,0,0,0]
weighted=[]
for j in range(1,31):
    t=A[j+4][K:K+j]
    mass,first=moments(t)
    h=mass
    if j==30:
        h=[int(c==t[0]) for c in range(5)]
    elif flat(mass):
        h=first
        weighted.append(j)
    assert not flat(h)
    hist=[sum(hist[(i-c)%5]*h[c] for c in range(5)) for i in range(5)]
print("tight table: weighted core ranks",weighted,"pin upper bound",4+1+2*len(weighted))
print("exact C5 masses with comparison weights (small labels in increasing order):",hist)
assert not flat(hist) and 4+1+2*len(weighted)<=15
```
