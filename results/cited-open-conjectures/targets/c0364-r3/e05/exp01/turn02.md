```python
import itertools
from collections import Counter
from functools import lru_cache
import numpy as np
from sympy import Matrix

# Exhaust all parity patterns at rank 7. A correction d has zero boundary
# and d == H mod 2. If R d >= -1, parity implies R(H+d) >= 0 for EVERY
# feasible H of that parity. Thus four such d exclude the entire class.
n = 7
pts = [(a,s-a) for s in range(n+1) for a in range(s+1)]
I = [p for p in pts if min(*p,n-sum(p)) > 0]
ix = {p:j for j,p in enumerate(I)}
R = []
for (a,b),(c,d) in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for x,y in pts:
        sites = [(x,y),(x+a,y+b),(x+c,y+d),(x+a+c,y+b+d)]
        if all(p in pts for p in sites):
            r = [0]*len(I)
            for p,v in zip(sites,(-1,1,1,-1)):
                if p in ix:
                    r[ix[p]] = v
            R.append(r)
R = np.array(R,dtype=np.int64)

# Bottom to top on diagonals. With lower rows b,c already placed, the
# three rhombus orientations bound the row entries and their differences.
@lru_cache(maxsize=24000)
def hist(k,b,c):
    if k == 0:
        return np.array([int(b[0]+b[1]+1 >= c[1])],dtype=np.int64)
    up = [b[i]+b[i+1]+1-c[i+1] if c else 10**6 for i in range(k+1)]
    L = [b[i+2]-b[i+1]-1 for i in range(k)]
    U = [b[i+1]-b[i]+1 for i in range(k)]
    m = (k-1)*(k-2)//2 if k >= 2 else 0
    ans = np.zeros(1 << (k*(k-1)//2),dtype=np.int64)
    if min(up[0],up[k]) < 0:
        return ans
    row = [0]*(k+1)
    def extend(i,mask):
        if i == k:
            if L[k-1] <= -row[i-1] <= U[k-1]:
                sub = hist(k-1,tuple(row),b)
                start = mask << m
                ans[start:start+len(sub)] += sub
            return
        for u in range(row[i-1]+L[i-1],min(row[i-1]+U[i-1],up[i])+1):
            row[i] = u
            extend(i+1,mask | ((u%2) << (i-1)))
    extend(1,0)
    return ans

h = hist(n-1,(0,)*(n+1),())
assert h[0] == 1 and len(h) == 1 << len(I)
print("rank",n,"total universal corrections",sum(map(int,h)),
      "parities by exact count (4 means >=4)",
      dict(sorted(Counter(int(min(v,4)) for v in h).items())),flush=True)
near = [[0],[12,6],[22,18,12],[32,28,24,18],[40,37,33,29,22],
        [46,45,42,38,32,22],[50,50,48,44,38,32,22],[54,54,52,50,44,38,32,22]]
mask4 = sum((near[x+y][x]%2)<<j for j,(x,y) in enumerate(I))
print("first rank-7 coefficient-four example: mask, universal corrections",
      mask4,int(h[mask4]),flush=True)

# For rejected parities check whether even rhombi can possibly pin a vertex.
# A nonzero integer kernel vector proves failure; full rank modulo p proves
# full rank over Q. Use exact rational algebra if lifting one vector fails.
def could_pin(A,p=1009):
    B = A.copy() % p
    r = 0
    piv = []
    for j in range(len(I)):
        nz = np.flatnonzero(B[r:,j])
        if not len(nz):
            continue
        i = r+int(nz[0])
        B[[r,i]] = B[[i,r]]
        row = B[r]*pow(int(B[r,j]),-1,p) % p
        B = (B-B[:,j:j+1]*row) % p
        B[r] = row
        piv.append(j)
        r += 1
    if r == len(I):
        return True
    j = next(j for j in range(len(I)) if j not in piv)
    z = np.zeros(len(I),dtype=np.int64)
    z[j] = 1
    z[piv] = (-B[:r,j]+p//2)%p-p//2
    if not np.any(A@z):
        return False
    return Matrix(A.tolist()).rank() == len(I)

maps = []
for perm in itertools.permutations(range(3)):
    mp = []
    for x,y in I:
        t = (x,y,n-x-y)
        mp.append(ix[(t[perm[0]],t[perm[1]])])
    maps.append(mp)

done = set()
survive = Counter()
excluded = Counter()
few = []
for u in range(1,len(h)):
    if h[u] >= 4 or u in done:
        continue
    orbit = {sum(((u>>j)&1)<<i for j,i in enumerate(mp)) for mp in maps}
    assert all(h[v] == h[u] for v in orbit)
    done.update(orbit)
    e = np.array([(u>>j)&1 for j in range(len(I))],dtype=np.int64)
    if could_pin(R[((R@e)%2)==0]):
        survive[int(h[u])] += len(orbit)
        few.append((u,int(h[u]),len(orbit)))
    else:
        excluded[int(h[u])] += len(orbit)
print("low-correction parities excluded by rank",dict(sorted(excluded.items())),
      "not excluded",dict(sorted(survive.items())),
      "unresolved symmetry orbits",len(few),"first 24",few[:24],flush=True)
```
