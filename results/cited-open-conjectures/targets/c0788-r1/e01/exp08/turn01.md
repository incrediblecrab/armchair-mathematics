```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb

# Smallest admissible parameter: exhaust all bases, slopes, and five-outlier choices.
n, m, d = 8, 4, 2
N = n*n
ALL = (1 << N) - 1
def pt(x, y):
    return x % n + n*(y % n)
def xy(p):
    return (p % n, p // n)
ADD = [[pt(x % n + y % n, x // n + y // n) for y in range(N)] for x in range(N)]
NEG = [pt(-x, -y) for x, y in map(xy, range(N))]
cols = [sum(1 << pt(x, y) for y in range(n) for x in range(n-a)) for a in range(n)]

@lru_cache(maxsize=120000)
def shift(mask, p):
    a, b = xy(p)
    w = cols[a]
    z = ((mask & w) << a) | ((mask & (ALL ^ w)) >> (n-a))
    h = n*b
    return ((z << h) & ALL) | (z >> (N-h))

def strand(x, y, s):
    plus, minus = [], []
    for k in range(m):
        lo, hi = k*(k+1)//2, k*(2*m-k-1)//2
        sums = {pt(k*x+2*t, k*y+2*s*t) for t in range(lo, min(hi+1, lo+m))}
        plus.append(sum(1 << p for p in sums))
        minus.append(tuple(NEG[p] for p in sorted(sums)))
    full = {pt(x+2*t, y+2*s*t) for t in range(m)}
    return (x,y,s), plus, minus, full

def layer(pre, st, j):
    z = 0
    for k in range(min(m-1,j)+1):
        a = pre[j-k]
        if a:
            for p in st[2][k]:
                z |= shift(a,p)
        if z == ALL:
            break
    return z

def advance(pre, st):
    return [layer(pre,st,j) for j in range(n+1)]

# Translate the even-even puncture to 0 and shear y -> y-s0*x.
# Here s0 is even, so the four labelled parity classes stay unchanged.
a = strand(0,0,0)
def options(i,j):
    return [strand(x,y,s) for x in range(i,n,2) for y in range(j,n,2)
            for s in range(0,m,d)]
B,C,D = options(1,0),options(0,1),options(1,1)
start = advance([1]+[0]*n,a)
cores = Counter()
passing = [Counter(),Counter()]
single_hist = [Counter(),Counter()]
best = [None,None]

def visit(kind, sts, F, candidates, chosen, sums):
    r = len(chosen)
    passing[kind][r] += 1
    if best[kind] is None or r > len(best[kind][1]):
        best[kind] = (tuple(st[0] for st in sts), chosen)
    if r == 5:
        return
    for idx, p in enumerate(candidates):
        new = [(j+1,ADD[p][z]) for j,z in sums]
        if not any((F[j] >> z) & 1 for j,z in new):
            visit(kind,sts,F,candidates[idx+1:],chosen+(p,),sums+new)

for b in B:
    ab = advance(start,b)
    for c in C:
        abc = advance(ab,c)
        for e in D:
            sts = (a,b,c,e)
            kind = int(any(st[0][2] for st in sts))
            cores[kind] += 1
            if any(abc[n-k] & e[1][k] for k in range(m)):
                continue
            # F[r] is the NEGATIVE of the exact (n-r)-term strand support.
            F = [layer(abc,e,n-r) for r in range(6)]
            assert not (F[0] & 1)
            outside = set(range(N)).difference(*(st[3] for st in sts))
            Q = sorted(p for p in outside if not ((F[1] >> p) & 1))
            single_hist[kind][len(Q)] += 1
            visit(kind,sts,F,Q,(),[(0,0)])

for kind,name in enumerate(("parallel control","nonparallel")):
    print(name, "normalized cores:", cores[kind],
          "passing (core,outlier-set) counts at sizes 0..5:",
          [passing[kind][r] for r in range(6)])
    print("singleton pool size -> number of surviving cores:", sorted(single_hist[kind].items()))
    if best[kind] is not None:
        params,Q = best[kind]
        A = {pt(x+2*t,y+2*s*t) for x,y,s in params for t in range(1,m)} | set(Q)
        assert len(A) == 4*(m-1)+len(Q)
        zeros = sum(pt(sum(p%n for p in T),sum(p//n for p in T)) == 0
                    for T in combinations(sorted(A),n))
        print("largest passing example: (x,y,s) =",params,"outliers =",list(map(xy,Q)),
              "|A| =",len(A),"direct zero count =",zeros,"of",comb(len(A),n))
        assert zeros == 0
```
