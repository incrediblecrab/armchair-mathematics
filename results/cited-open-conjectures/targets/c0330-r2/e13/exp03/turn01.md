```python
from itertools import combinations
from collections import Counter
import math, shutil, numpy as np

E = set(combinations(range(4), 2)) | {(i,j) for i in range(4) for j in range(4,15)}
E |= {(4,11),(4,5),(5,8),(7,8),(12,13),(13,14),(4,10),(5,6),(8,9)}
N = [sum(1 << (x ^ y ^ v) for x,y in E if v in (x,y)) for v in range(15)]
assert len(E) == 59
U = np.arange(1 << 15, dtype=np.uint16)
wt = np.array([int(x).bit_count() for x in range(1 << 15)], dtype=np.uint8)
om = np.zeros(1 << 15, dtype=np.uint8)
for m in range(1,1 << 15):
    i = (m & -m).bit_length()-1
    om[m] = max(om[m ^ (1<<i)], 1 + int(om[m & N[i]]))
# A missing old neighbor which cannot share an all-old K4 with this row
# must use the other newcomer in its common K4.
need = np.zeros(len(U), dtype=np.uint16)
for v in range(15):
    need |= (((U & (1<<v)) == 0) & (om[U & N[v]] < 4)).astype(np.uint16) << v

def perm(swaps):
    p = list(range(15))
    for x,y in swaps:
        p[x],p[y] = p[y],p[x]
    return tuple(p)
gens = [perm([x]) for x in [(0,1),(1,2),(2,3),(10,11),(7,9),(12,14)]]
gens += [perm([(4,8),(10,7),(11,9)])]
identity = tuple(range(15))
group, stack = {identity}, [identity]
while stack:
    p = stack.pop()
    for q in gens:
        r = tuple(p[q[i]] for i in range(15))
        if r not in group:
            group.add(r)
            stack.append(r)
P = np.zeros((len(group),len(U)), dtype=np.uint16)
for i,p in enumerate(sorted(group)):
    assert all(tuple(sorted((p[x],p[y]))) in E for x,y in E)
    for j in range(15):
        P[i] |= ((U >> j) & 1) << p[j]
rep = P.min(axis=0)
hist = Counter()
pairs = []
for z in [1,0]:
    for a0 in U[(rep == U) & (wt + z >= 5) & (2*wt + z <= 14)]:
        a = int(a0)
        na = int(need[a])
        if na and not z:
            continue
        ok = (wt >= wt[a]) & (wt + int(wt[a]) + z <= 14)
        ok &= (wt != wt[a]) | (rep >= a)
        if z:
            ok &= (U & na == na) & (need & a == need)
            B = U[ok]
            common = B & a
            for v in range(15):
                bad = ((need[B] | na) & (1<<v)) != 0
                B = B[~bad | (om[common & N[v]] >= 3)]
                common = B & a
        else:
            B = U[ok & (need == 0) & (om[U & a] >= 4)]
        if not len(B):
            continue
        stab = np.flatnonzero(P[:,a] == a)
        B = B[P[np.ix_(stab,B)].min(axis=0) == B]
        for b0 in B:
            b = int(b0)
            if rep[b] == a and P[P[:,b] == a,a].min() < b:
                continue
            cost = int(wt[a]) + int(wt[b]) + z
            pairs.append((a,b,z))
            hist[z,cost] += 1
print("seed edges",len(E),"group",len(group),"a6",10,
      "benchmark",math.comb(4,2)+4*13+(13-13//10))
print("Unordered attachment orbits passing all newcomer common-K4 tests before deletions:")
print(sorted(hist.items()), "total", len(pairs))
print("degree-4 rows excluded: their four neighbors must be universal by the common-K4 test; a universal vertex costs at least 16+sat(16,K3 join P6)=70")
print("available compiler:",shutil.which("g++") or shutil.which("clang++"))
```
