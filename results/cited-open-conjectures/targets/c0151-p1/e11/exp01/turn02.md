```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import shutil, time
import numpy as np
from scipy.optimize import linprog

print("Previous runner in memory:", "test_block" in globals(),
      "geng:", shutil.which("geng") or shutil.which("nauty-geng"), flush=True)
start = time.monotonic()

def adj(g, n):
    a = [0]*n
    for j in range(n):
        for i in range(j):
            if g >> (j*(j-1)//2+i) & 1:
                a[i] |= 1 << j
                a[j] |= 1 << i
    return tuple(a)

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s -= b

def canon(a):
    n = len(a)
    def visit(cells):
        while True:
            new = []
            for cell in cells:
                bins = {}
                for i in bits(cell):
                    key = tuple((a[i] & c).bit_count() for c in cells)
                    bins[key] = bins.get(key, 0) | (1 << i)
                new.extend(bins[k] for k in sorted(bins))
            if len(new) == len(cells):
                break
            cells = new
        if len(cells) == n:
            order = [c.bit_length()-1 for c in cells]
            return sum(((a[j] >> i) & 1) << (v*(v-1)//2+u)
                       for v,j in enumerate(order) for u,i in enumerate(order[:v]))
        _, k = min((c.bit_count(), k) for k,c in enumerate(cells) if c & (c-1))
        c = cells[k]
        seen = []
        out = []
        for i in bits(c):
            if any(not ((a[i]^a[j]) & ~((1 << i)|(1 << j))) for j in seen):
                continue
            seen.append(i)
            b = 1 << i
            out.append(visit(cells[:k]+[b,c^b]+cells[k+1:]))
        return min(out)
    return visit([(1 << n)-1])

need = {10:28}
for n in range(10, 1, -1):
    need[n-1] = need[n] - (2*need[n]//n)
pool = {0}
for n in range(2, 11):
    prev, pool = pool, set()
    for g in prev:
        a = adj(g,n-1)
        m = g.bit_count()
        tris = [(1<<i)|(1<<j)|(1<<k) for i,j,k in combinations(range(n-1),3)
                if (a[i]>>j) & (a[j]>>k) & (a[i]>>k) & 1]
        dlo = max(0, need[n]-m)
        dhi = min(min(map(int.bit_count,a))+1, 28-m if n==10 else n-1)
        for d in range(dlo, dhi+1):
            required = sum(1<<i for i,v in enumerate(a) if v.bit_count()<d)
            for L in combinations(range(n-1),d):
                s = sum(1<<i for i in L)
                if (s & required) != required or any((s & t) == t for t in tris):
                    continue
                a2 = tuple(v | (((s>>i)&1) << (n-1)) for i,v in enumerate(a))+(s,)
                pool.add(canon(a2))
    print("order", n, "edge floor", need[n], "classes", len(pool),
          "elapsed", round(time.monotonic()-start,1), flush=True)

def connected(a):
    s = 1
    while True:
        t = s
        for i in bits(s):
            t |= a[i]
        if t==s:
            return t==(1<<len(a))-1
        s=t

def indep(a):
    out = [0]
    for i, v in enumerate(a):
        out.extend([s | (1 << i) for s in out if not s & v])
    return out

def color3(a, ind):
    full = (1<<len(a))-1
    inds = set(ind)
    for s in ind:
        left = full^s
        t = left
        while t:
            if t in inds and (left^t) in inds:
                return True
            t = (t-1)&left
    return False

def addable(a, i, j):
    if (a[i]>>j)&1:
        return False
    s=a[i]&a[j]
    return not any(a[k]&s for k in bits(s))

def screens(a, ind, pairs=False):
    rows = list(np.eye(10,dtype=int))
    for s in ind[1:]:
        t = 0
        for i in bits(s):
            t |= a[i]
        rows.append([9*((t>>j)&1)-4-6*((s>>j)&1) for j in range(10)])
    if pairs:
        for i,j in combinations(range(10),2):
            if addable(a,i,j):
                rows.append([9*(((a[i]^a[j])>>k)&1)-16*(k in (i,j))
                             for k in range(10)])
    # Used solely to prioritize targets, not to certify exclusions.
    F = np.array(rows)
    opt = linprog([0]*10+[-1], A_ub=np.c_[-F,np.ones(len(F))],
                  b_ub=np.zeros(len(F)), A_eq=[[1]*10+[0]], b_eq=[1],
                  bounds=[(0,None)]*10+[(None,None)],method="highs")
    return opt.x[-1] if opt.success else None

target = canon(adj(12608878368396,10))
cores, single, paired = [], [], []
for g in sorted(pool):
    a=adj(g,10)
    ind=indep(a)
    if (len(set(a))!=10 or not connected(a)
        or not connected(tuple(1023^(1<<i)^v for i,v in enumerate(a)))
        or not any(addable(a,i,j) for i,j in combinations(range(10),2))
        or color3(a,ind)):
        continue
    cores.append(g)
    v=screens(a,ind)
    if v is None or v > 1e-8:
        single.append(g)
        u=screens(a,ind,True)
        if u is None or u > 1e-8:
            paired.append(g)
print("canonical ID of named graph:",target, "in cores/single/paired:",
      [target in x for x in (cores,single,paired)])
print("nonmaximal structural cores:",len(cores),"single:",len(single),"paired:",len(paired))
print("single screen IDs:",single)
print("paired screen IDs:",paired)
```
