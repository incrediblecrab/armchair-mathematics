```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement
from ctypes.util import find_library
from importlib.util import find_spec
from shutil import which

n = 8
L = (25,23,21,20,11,10,1,0)
N = (28,26,25,23,21,19,10,9)
p, q = 2, 16
W = tuple(b-a for a,b in zip(L,N))
C = tuple(combinations(range(n),3))
idx = {c:j for j,c in enumerate(C)}
def le(a,b):
    return all(x <= y for x,y in zip(a,b))
def dominant(x):
    return all(a >= b for a,b in zip(x,x[1:]))

@cache
def suffix(w,bound):
    # Remaining triple columns, read from right to left; current partition is N-w.
    d, mod = divmod(sum(w),3)
    assert mod == 0
    if not d:
        return ((),)
    if max(w) > d:
        return ()
    if any(sum(w[t+1:]) > (2-i)*d for i,t in enumerate(bound)):
        return ()
    forced = {i for i,a in enumerate(w) if a == d}
    out = []
    for c in C:
        if not le(c,bound) or not forced.issubset(c) or not all(w[i] for i in c):
            continue
        v = list(w)
        for i in c:
            v[i] -= 1
        if not dominant(tuple(b-a for a,b in zip(v,N))):
            continue
        for tail in suffix(tuple(v),c):
            out.append((idx[c],)+tail)
    return tuple(out)

tableaux = {}
for singles in combinations_with_replacement(range(n),p):
    x = list(L)
    for i in reversed(singles):
        x[i] += 1
        if not dominant(x):
            break
    else:
        w = tuple(b-a for a,b in zip(x,N))
        if min(w) < 0:
            continue
        for word in suffix(w,(min(singles),6,7)):
            vec = tuple(word.count(j) for j in range(len(C)))
            assert vec not in tableaux
            tableaux[vec] = singles

def maximal(c, mask):
    mask |= 1 << idx[c]
    if c == C[-1]:
        yield mask
    for i in range(3):
        if c[i]+1 < (c[i+1] if i<2 else n):
            yield from maximal(c[:i]+(c[i]+1,)+c[i+1:],mask)
chains = list(maximal(C[0],0))
supports = {v:sum(1<<j for j,a in enumerate(v) if a) for v in tableaux}
cover_counts = Counter()
for mask in chains:
    for v,s in supports.items():
        if s & ~mask == 0:
            cover_counts[v] += 1
assert set(cover_counts) == set(tableaux)
print("control: maximal chains, chain-labelled hits, unique triple vectors:",
      len(chains), sum(cover_counts.values()), len(cover_counts), flush=True)
print("control counts grouped by one-based singleton word:",
      sorted(Counter(tuple(i+1 for i in s) for s in tableaux.values()).items()))
assert len(chains) == 6006 and len(cover_counts) == 61

def rigid(a,b,c):
    if not le(a,c) or not le(b,c):
        return False
    r = len(a)
    cells = [(i,j) for i in range(r) for j in range(c[i]-1,a[i]-1,-1)]
    used = [0]*r
    grid = {}
    def rec(t):
        if t == len(cells):
            return 1
        i,j = cells[t]
        count = 0
        for k in range(grid.get((i-1,j),-1)+1,grid.get((i,j+1),r-1)+1):
            if used[k] == b[k] or (k and used[k] == used[k-1]):
                continue
            used[k] += 1
            grid[i,j] = k
            count += rec(t+1)
            del grid[i,j]
            used[k] -= 1
            if count >= 2:
                break
        return count
    return rec(0) == 1

horn = []
for r in range(1,n):
    subsets = list(combinations(range(n),r))
    part = {I:tuple(i-j for j,i in reversed(list(enumerate(I)))) for I in subsets}
    bydegree = defaultdict(list)
    for I in subsets:
        bydegree[sum(part[I])].append(I)
    for I in subsets:
        for J in subsets:
            for K in bydegree[sum(part[I])+sum(part[J])]:
                if rigid(part[I],part[J],part[K]):
                    horn.append((I,J,K))

def margin(h,l,p,q,v):
    I,J,K = h
    return sum(l[i] for i in I) + p*(0 in J) + q*sum(j<3 for j in J) - sum(v[k] for k in K)

ms = [margin(h,L,p,q,N) for h in horn]
print("control: rigid inequalities, minimum margin, multiplicity of minimum:",
      len(horn),min(ms),ms.count(min(ms)))
assert len(horn) == 8499 and min(ms) == 2

h0 = ((0,1,2,4,6),(0,3,4,5,6),(2,3,4,5,7))
assert h0 in horn and margin(h0,L,p,q,N) == 2
for size,sp,sq in [(5,2,1),(6,0,2)]:
    hist = Counter()
    for S in combinations(range(n),size):
        l = tuple(sum(s>i for s in S) for i in range(n))
        v = tuple(a+(i in S) for i,a in enumerate(l))
        hist[margin(h0,l,sp,sq,v)] += 1
    print("seed (p,q)",(sp,sq),"margin histogram at displayed blocker:",sorted(hist.items()))
    assert min(hist) > 2

print("unbounded exact solver interfaces:",
      {s: bool(find_spec(s)) for s in ("z3","islpy","pysmt")},
      {s: find_library(s) for s in ("z3","isl")},
      {s: which(s) for s in ("z3","cvc5","isl")})
```
