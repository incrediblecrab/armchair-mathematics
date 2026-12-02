```python
from pathlib import Path
import tempfile, sys, json, time

work = Path(tempfile.mkdtemp(prefix="dd59_"))
print("workspace", work, flush=True)
(work / "slab.py").write_text(r'''
from functools import lru_cache
import numpy as np

def gray(t):
    return t ^ (t >> 1)

def rank(x):
    t = 0
    while x:
        t ^= x
        x >>= 1
    return t

def rots(x,n):
    mask = (1 << n) - 1
    for _ in range(n):
        yield x
        x = ((x << 1) & mask) | (x >> (n-1))

def autom(q,n):
    # Forbid every first mismatch that makes a rotation rank smaller than q.
    # Trailing zero digits of q introduce no forbidden pattern.
    if q == 0:
        return [(0,0)]
    if q == 1 << n:
        return [(-1,-1)]
    z = (q & -q).bit_length()-1
    t = q >> z
    m = n-z
    p = tuple(map(int, format(gray(t), f"0{m}b")))
    bits = tuple(map(int, format(t, f"0{m}b")))
    fail = [0]*m
    for i in range(1,m):
        k = fail[i-1]
        while k and p[k] != p[i]:
            k = fail[k-1]
        fail[i] = k + (p[k] == p[i])
    A = []
    for i in range(m):
        row = []
        for b in (0,1):
            j = A[fail[i-1]][b] if i else 0
            if j < 0 or (b != p[i] and bits[i]):
                row.append(-1)
            elif b == p[i]:
                row.append(i+1 if i+1 < m else fail[-1])
            else:
                row.append(j)
        A.append(tuple(row))
        if row[p[i]] < 0:
            break
    return A

@lru_cache(None)
def ge(q,n):
    A = autom(q,n)
    M = np.zeros((len(A),len(A)),dtype=np.int64)
    for i,row in enumerate(A):
        for j in row:
            if j >= 0:
                M[i,j] += 1
    # n <= 59: even before division all counts fit in signed int64.
    total = int(np.trace(np.linalg.matrix_power(M,n)))
    total -= int(q == 0) + int(q <= rank((1 << n)-1))
    assert total >= 0 and total % n == 0, (n,q,total)
    return total//n

@lru_cache(None)
def weights(q,n):
    A = autom(q,n)
    d = len(A)
    f = np.zeros((d,d,n+1),dtype=np.int64)
    for i in range(d):
        f[i,i,0] = 1
    for L in range(n):
        h = np.zeros_like(f)
        for i,row in enumerate(A):
            for b,j in enumerate(row):
                if j >= 0:
                    h[j,:,b:b+L+1] += f[i,:,:L+1]
        f = h
    c = f.trace(axis1=0,axis2=1)
    c[0] -= int(q == 0)
    c[n] -= int(q <= rank((1 << n)-1))
    assert np.all(c >= 0) and np.all(c % n == 0)
    ans = tuple(map(int,c//n))
    assert sum(ans) == ge(q,n)
    return ans

def endpoints(lo,hi,n):
    a,b = ge(lo,n),ge(hi,n)
    assert a > b
    def select(target):
        l,h = lo,hi
        while h-l > 1:
            m = (l+h)//2
            if ge(m,n) > target:
                l = m
            else:
                h = m
        return l
    return select(a-1),select(b)

def crossings(C,u,v):
    occupied = [i for i,c in enumerate(C) if c]
    lo,hi = min(occupied),max(occupied)
    f = 0
    F = []
    errors = []
    for k,c in enumerate(C):
        f = 2*c - (u == k) - (v == k) - f
        F.append(f)
        if f < 0 or (lo <= k < hi and f == 0) or (k >= hi and f != 0):
            errors.append((k,f))
    assert errors or sum(F) == sum(C)-1
    return F,errors
''')
sys.path.insert(0,str(work))
from slab import *

# Independent all-rotation control; checks both the polynomial traces and
# the exact endpoint selection, including empty bins.
n = 11
minima = sorted({min(rank(y) for y in rots(x,n)) for x in range(1,(1<<n)-1)})
for q in range(1025):
    lo = q << (n-10)
    H = [0]*(n+1)
    for t in minima:
        if t >= lo:
            H[gray(t).bit_count()] += 1
    assert tuple(H) == weights(lo,n)
    if q < 1024:
        inside = [t for t in minima if lo <= t < lo+2]
        if inside:
            assert endpoints(lo,lo+2,n) == (inside[0],inside[-1])
print("n=11 all 1025 threshold histograms and occupied-bin endpoints matched", flush=True)

n = 59
start = time.monotonic()
B = 1 << (n-10)
cuts = [ge(q*B,n) for q in range(1025)]
occupied = [q for q in range(1024) if cuts[q] > cuts[q+1]]
print("n=59 occupied",len(occupied),"total",cuts[0],flush=True)
rows, bad = [], []
min_internal = None
for q in occupied:
    lo,hi = q*B,(q+1)*B
    C = [a-b for a,b in zip(weights(lo,n),weights(hi,n))]
    assert min(C) >= 0 and sum(C) == cuts[q]-cuts[q+1]
    a,b = endpoints(lo,hi,n)
    assert all(t == min(rank(y) for y in rots(gray(t),n)) for t in (a,b))
    F,err = crossings(C,gray(a).bit_count(),gray(b).bit_count())
    if err:
        bad.append((q,a,b,err))
    support = [k for k,c in enumerate(C) if c]
    for k in range(min(support),max(support)):
        key = (F[k],q,k)
        if min_internal is None or key < min_internal:
            min_internal = key
    rows.append([q,a,b,C])
(work/"bins.json").write_text(json.dumps(rows))
print("weight crossing failures",bad,"minimum internal (crossings,bin,k)",min_internal)
print("endpoint samples (bin,first,last,count)",
      [(q,a,b,sum(C)) for q,a,b,C in (rows[0],rows[len(rows)//2],rows[-1])])
print("sum of bin sizes",sum(sum(row[3]) for row in rows),
      "expected",((1<<n)-2)//n,"seconds",round(time.monotonic()-start,2))
```
