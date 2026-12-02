```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import reduce, lru_cache
from operator import and_, or_
from fractions import Fraction
from math import gcd
import numpy as np

V = tuple(range(7))
L = tuple((i, (i+1)%7, (i+3)%7) for i in V)
pairs = tuple(combinations(V, 2))
pc = np.array([i.bit_count() for i in range(1 << 18)], dtype=np.int32)

def rot(x, t, n):
    return ((x << t) & ((1 << n)-1)) | (x >> (n-t))

def cert(n, D, t):
    A = [rot(D, x, n) for x in t]
    def cube(I):
        return reduce(and_, (A[j] for j in I))
    def f(I):
        return 1 << cube(I).bit_count()
    blocks = [[f(I) for I in L], [f(set(V)-set(q)) for q in pairs],
              [f(set(V)-{j}) for j in V], [f(V)]]
    N = sum(c*sum(b) for c,b in zip((1,-1,3,-6),blocks))
    C = [cube(I) for I in L]
    assert N == sum(any(x & ~z == 0 for z in C) for x in range(1 << n))
    starts = [i for i in range(n) if (D >> i)&1 and not (D >> ((i-1)%n))&1]
    runs = [(i, next(h for h in range(1,n) if not (D >> ((i+h)%n))&1))
            for i in starts]
    return (n,runs,t,blocks,N,1 << D.bit_count())

seed = cert(7, (1<<0)|(1<<4)|(1<<6), V)
assert seed[-2:] == (8,8)
print("seed:",seed,flush=True)

# Search by the EFFECTIVE number k of distinct translates, permitting any
# coincidences among the seven offsets. Discard a pattern with a common
# witness: its entire family lies in that witness's star.
planes, seen = [], set()
for p in permutations(V):
    key = tuple(sorted(sum(1 << p[j] for j in I) for I in L))
    if key not in seen:
        seen.add(key)
        planes.append(p)
assert len(planes) == 30

patterns = {}
for k in range(1,8):
    catalog = {}
    for extra in combinations_with_replacement(range(k), 7-k):
        labels = sorted(tuple(range(k)) + extra)
        for p in planes:
            b = tuple(labels[j] for j in p)
            images = {reduce(or_, (1 << b[j] for j in I)) for I in L}
            H = tuple(sorted(x for x in images if not any(
                y != x and y & x == y for y in images)))
            if reduce(and_,H) or H in catalog:
                continue
            coeff = {}
            for r in range(1,len(H)+1):
                for sub in combinations(H,r):
                    u = reduce(or_,sub)
                    coeff[u] = coeff.get(u,0) + (1 if r%2 else -1)
            catalog[H] = (b,[(u,c) for u,c in coeff.items() if c])
    patterns[k] = [(H,b,weights) for H,(b,weights) in catalog.items()]
print("non-common-witness image patterns by effective k:",
      [len(patterns[k]) for k in range(1,8)],flush=True)

@lru_cache(None)
def tables(p,k):
    seen,T = set(),[]
    for tail in combinations(range(1,p),k-1):
        row = (0,) + tail
        z = sum(1 << t for t in row)
        if z in seen:
            continue
        T.append(row)
        seen.update(rot(z,t,p) for t in range(p))
    T = np.array(T,dtype=np.int32)
    pos = 1 << T
    idx = np.zeros((1 << k,len(T)),dtype=np.int32)
    for j in range(k):
        a = 1 << j
        idx[a:2*a] = idx[:a] | pos[:,j]
    return T,idx

def complements(n):
    full,seen = (1 << n)-1,set()
    units = [u for u in range(1,n) if gcd(u,n)==1]
    for D in range(1,full):
        if D in seen or D.bit_count()>n-4 or (D & ~rot(D,1,n)).bit_count()>3:
            continue
        for u in units:
            E = sum(1 << (u*j%n) for j in range(n) if (D>>j)&1)
            seen.update(rot(E,t,n) for t in range(n))
        yield D

tested, live, ties = ([0]*8 for _ in range(3))
best = [None]*8
for n in range(7,19):
    for D in complements(n):
        p = next(t for t in range(1,n+1) if rot(D,t,n)==D)
        target = 1 << D.bit_count()
        # The index is a subset of the p distinct shift positions.
        a = np.empty(1 << p,dtype=np.int32)
        a[0] = (1 << n)-1
        for j in range(p):
            s = 1 << j
            a[s:2*s] = a[:s] & rot(D,j,n)
        f = 1 << pc[a]
        for k in range(3,min(7,p)+1):
            if not patterns[k]:
                continue
            T,idx = tables(p,k)
            F = f[idx]
            for H,b,weights in patterns[k]:
                tested[k] += len(T)
                high = np.flatnonzero(8*np.maximum.reduce([F[z] for z in H]) > target)
                if not len(high):
                    continue
                live[k] += len(high)
                N = sum(c*F[z,high] for z,c in weights)
                wins = np.flatnonzero(N > target)
                if len(wins):
                    t = tuple(int(T[high[wins[0]],v]) for v in b)
                    out = cert(n,D,t)
                    assert out[-2] == N[wins[0]] > out[-1]
                    print("COUNTEREXAMPLE:",out,flush=True)
                    raise SystemExit
                ties[k] += int(np.count_nonzero(N == target))
                below = np.flatnonzero(N < target)
                if len(below):
                    h = below[np.argmax(N[below])]
                    val = int(N[h])
                    if best[k] is None or val*best[k][1] > best[k][0]*target:
                        t = tuple(int(T[high[h],v]) for v in b)
                        best[k] = (val,target,n,D,t)
    print("through",n,"tested",sum(tested),"ties by k=3..7",ties[3:],
          "best strict among unpruned",
          [str(Fraction(x[0],x[1])) if x else None for x in best[3:]],flush=True)
print("tested, unpruned by k:",tested[3:],live[3:],flush=True)
for k,x in enumerate(best):
    if x:
        val,target,n,D,t = x
        out = cert(n,D,t)
        assert out[-2:] == (val,target)
        print("best unpruned strict, k =",k,out,flush=True)
```
