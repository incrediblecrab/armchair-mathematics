```python
from itertools import combinations_with_replacement, product
from functools import lru_cache
from math import comb
from fractions import Fraction
from pathlib import Path
import tempfile, json

work = Path(tempfile.mkdtemp(prefix="fivepartite-w16-"))
w = (16, 16, 8, 3, 2, 0, 0)
bounds = ((0,1,6), (0,3,3), (0,5,0), (1,1,2), (1,2,0))
rows = []
for r in range(13, 29):
    q = comb(r, 3)
    p = [[comb(x,j)*comb(r-x,3-j) for j in range(4)] for x in range(r+1)]
    pairs = {}
    for a,b in combinations_with_replacement(range(r+1), 2):
        v = [0]*7
        for i,j in product(range(4), repeat=2):
            v[i+j] += p[a][i]*p[b][j]
        pairs[a,b] = v
    results = []
    for a,b,c in combinations_with_replacement(range(r+1), 3):
        d = 2*r-a-b-c
        if not c <= d <= r:
            continue
        u,v = pairs[a,b], pairs[c,d]
        M = sum(y*z*w[min(i+j,12-i-j)] for i,y in enumerate(u) for j,z in enumerate(v))
        results.append((M,(a,b,c,d)))
    M = max(m for m,_ in results)
    best = [x for m,x in results if m == M]
    gap = 16*q**4 - 15*M
    row = (r,len(results),best,M,gap,q**5-(15*q*M//16))
    rows.append(row)
    print("r, profiles, maximizers, M, strict margin, guaranteed light selections:", *row)
print("endpoint mean:", Fraction(15*rows[-1][3],comb(28,3)**4))
(work/"profiles.json").write_text(json.dumps(rows))

def degrees(t, h=15):
    i,j,k = t
    return (2,)*i + (3,)*j + (4,)*k + (5,)*(h-i-j-k)

admitted = [(i,j,k) for i in range(2) for j in range(6) for k in range(8)
            if 8*i+3*j+2*k < 16]
minimal = {t for t in admitted if not any(
    u != t and all(a<=b for a,b in zip(degrees(u),degrees(t))) for u in admitted)}
assert minimal == set(bounds)
print("admitted triples:",len(admitted),"minimal:",sorted(minimal))

# Each row of an allocation is (A,B,T,I) in one class.
# For cuts forbid A->B; for Hall forbid (A union I)->(B union I).
# Thus A can send only into A,T and B can receive only from B,T.
# Test necessary individual and total degree capacities, not sufficiency.
@lru_cache(None)
def options(caps, total):
    h = len(caps)
    return tuple(t for t in admitted if sum(t)<=h
                 and sum(degrees(t,h))<=total
                 and all(x<=y for x,y in zip(degrees(t,h),caps)))

def capacities(counts, dels):
    h,s = sum(counts),sum(dels)
    indiv = tuple(sorted(h+s-x-t for x,t in zip(counts,dels) for _ in range(x)))
    total = comb(h,2)-sum(comb(x,2) for x in counts)+h*s-sum(x*t for x,t in zip(counts,dels))
    return options(indiv,total)

def possible(alloc):
    A,B,T,I = map(tuple,zip(*alloc))
    oa,ob = capacities(A,T),capacities(B,T)
    if not oa or not ob:
        return []
    icaps = tuple(sorted(min(sum(A)+sum(T)-a-t,sum(B)+sum(T)-b-t)
                         for a,b,t,i in alloc for _ in range(i)))
    oi = options(icaps,sum(icaps))
    ret = []
    for bound in bounds:
        # Unassigned labels go on T, whose degree caps are not needed.
        for x,y,z in product(oa,ob,oi):
            left = tuple(bound[n]-x[n]-y[n]-z[n] for n in range(3))
            if min(left)>=0 and sum(left)<=sum(T):
                ret.append(bound)
                break
    return ret

types = [z for z in product(range(4), repeat=4) if sum(z)==3]
data = {}
for mode in ("hall","cut"):
    seen = 0
    survivors = []
    for alloc in combinations_with_replacement(types,5):
        a,b,t,i = map(sum,zip(*alloc))
        if a>b:
            continue  # global arc reversal
        if mode=="cut":
            if i or t>2 or not a:
                continue
        else:
            # A deficient left set S admits B' disjoint from N+(S)
            # with |S|+|B'|=16. I=S intersection B' lies in one class.
            if i!=t+1 or sum(z[3]>0 for z in alloc)!=1:
                continue
        seen += 1
        keep = possible(alloc)
        if keep:
            survivors.append((alloc,keep))
    data[mode] = survivors
    print(mode,"canonical allocations",seen,"survivors",len(survivors))
    from collections import Counter
    for bd in bounds:
        hist = Counter(tuple(map(sum,zip(*al))) for al,keep in survivors if bd in keep)
        print(" ",bd, sorted(hist.items()))
(work/"alloc.json").write_text(json.dumps(data))
print("workspace:",work)
```
