```python
from collections import Counter, deque
from fractions import Fraction as F
import numpy as np
from sympy import divisors, factorint, n_order

def field(m):
    q = 1 << m
    n = q - 1
    def mul(a, b, f):
        v = 0
        while b:
            if b & 1:
                v ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= f
        return v
    def xp(e, f):
        x, y = 2, 1
        while e:
            if e & 1:
                y = mul(x, y, f)
            x = mul(x, x, f)
            e >>= 1
        return y
    primes = tuple(factorint(n))
    f = next(f for f in range(q+1, 2*q, 2)
             if xp(n, f) == 1 and all(xp(n//p, f) != 1 for p in primes))
    pw = np.empty(n, np.int32)
    x = 1
    for i in range(n):
        pw[i] = x
        x <<= 1
        if x & q:
            x ^= f
    assert x == 1
    lg = np.zeros(q, np.int32)
    block = 1 << 18
    for i in range(0, n, block):
        j = min(i+block, n)
        lg[pw[i:j]] = np.arange(i, j, dtype=np.int32)
    tr = np.zeros(q, np.int8)
    for j in range(m):
        e, s = int(lg[1 << j]), 0
        for _ in range(m):
            s ^= int(pw[e])
            e = 2*e % n
        assert s in (0, 1)
        tr[1 << j:2 << j] = tr[:1 << j] ^ s
    return f, pw, lg, tr[pw]

def quotient(pw, lg, k):
    t = len(pw)//k
    orb = np.full(t+1, -1, np.int32)
    reps = []
    for r in range(t):
        if orb[r] >= 0:
            continue
        j = len(reps)
        reps.append(r)
        s = r
        while orb[s] < 0:
            orb[s] = j
            s = (2*s) % t
    z = len(reps)
    orb[t] = z
    H = pw[::t]
    def destinations(h, x):
        y = h ^ x
        a = lg[y] % t
        a[y == 0] = t
        return orb[a]
    rows = []
    for r in reps:
        x = pw[r]
        if z+1 <= k:
            w = np.zeros(z+1, np.int64)
            for s in range(0, k, 1 << 18):
                ids = destinations(H[s:s+(1 << 18)], x)
                w += np.bincount(ids, minlength=z+1)
            ids = np.flatnonzero(w)
            w = w[ids]
        else:
            ids, w = np.unique(destinations(H, x), return_counts=True)
        assert int(w.sum()) == k
        rows.append((ids, w))
    rows.append((np.array([orb[0]]), np.array([k])))
    return rows

def analyze(rows, P, k, theta):
    z = len(rows)-1
    ds = np.full((P,z+1), -1, np.int32)
    ds[0,z] = 0
    queue = deque([(0,z)])
    while queue:
        h, r = queue.popleft()
        h2 = (h+1) % P
        ids = rows[r][0]
        new = ids[ds[h2,ids] < 0]
        ds[h2,new] = ds[h,r]+1
        queue.extend((h2,int(s)) for s in new)
    if ds.min() < 0:
        return "disconnected", None
    d = int(ds.max())
    ia = [None]*(d+1)
    for h in range(P):
        for r,(ids,w) in enumerate(rows):
            i = int(ds[h,r])
            delta = ds[(h+1)%P,ids]-i
            assert np.all(np.abs(delta) <= 1)
            bc = int(w[delta == 1].sum()), int(w[delta == -1].sum())
            if ia[i] is not None and ia[i] != bc:
                return "not_DR", None
            ia[i] = bc
    u = [F(1)]
    for i,(b,c) in enumerate(ia):
        a = k-b-c
        rhs = (theta-a)*u[i] - (c*u[i-1] if i else 0)
        if b:
            u.append(rhs/b)
        else:
            assert i == d and rhs == 0
    assert u[1] == F(theta,k) and all(x > y for x,y in zip(u,u[1:]))
    R = {i:i*i*(1-u[1])/(1-u[i]) for i in range(d//2+1,d+1)}
    return "DR", (ia,u,R)

def scan(m, only=None):
    f,pw,lg,tr = field(m)
    n = len(pw)
    counts, records = Counter(), []
    for k in map(int, divisors(n)):
        if k == 1 or (only is not None and k != only) or n_order(2,k) != m:
            continue
        t = n//k
        p = k - 2*tr.reshape(k,t).sum(axis=0,dtype=np.int32)
        assert int(p.sum(dtype=np.int64)) == -1
        rows = quotient(pw,lg,k)
        for P,name,theta in ((2,"double",int(np.abs(p).max())),
                             (1,"base",int(p.max()))):
            status,data = analyze(rows,P,k,theta)
            counts[name,status] += 1
            if status != "DR":
                continue
            ia,u,R = data
            d = len(u)-1
            if d < 5:
                continue
            i = max((i for i in R if i <= d-2), key=R.get)
            j = max((d-1,d),key=R.get)
            wins = tuple(s for s in R if R[s] == max(R.values()))
            records.append((m,k,name,d,theta,wins,i,j,str(R[i]/R[j])))
            if m == 11 and k == 23 and P == 2:
                assert list(R.values()) == [F(77,8),F(1925,141),F(63,4),F(343,23)]
            if R[i] > R[j]:
                gap = lambda s: i*i*(1-u[s])-s*s*(1-u[i])
                print("HIT", m,k,name,hex(f),theta,ia,list(map(str,u)),
                      i,str(gap(d-1)),str(gap(d)),flush=True)
    return counts, records

print("control",scan(11,23),flush=True)
total = Counter()
for m in range(21,26):
    counts, records = scan(m)
    total.update(counts)
    print("degree",m,dict(counts),flush=True)
    print("d>=5 (m,k,mode,d,theta,winners,best interior,best endpoint,ratio):",
          records,flush=True)
print("21<=m<=25 totals",dict(total))
```
