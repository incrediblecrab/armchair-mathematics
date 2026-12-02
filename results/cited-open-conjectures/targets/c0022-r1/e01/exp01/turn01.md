```python
import numpy as np
from collections import Counter
from fractions import Fraction as F
from sympy import divisors, factorint, n_order

def mul(a, b, f, q):
    v = 0
    while b:
        if b & 1:
            v ^= a
        b >>= 1
        a <<= 1
        if a & q:
            a ^= f
    return v

def xp(e, f, q):
    a, v = 2, 1
    while e:
        if e & 1:
            v = mul(v, a, f, q)
        a = mul(a, a, f, q)
        e >>= 1
    return v

def field(m):
    q = 1 << m
    n = q - 1
    primes = list(factorint(n))
    for f in range(q + 1, 2*q, 2):
        if xp(n, f, q) == 1 and all(xp(n//p, f, q) != 1 for p in primes):
            break
    else:
        raise ArithmeticError("no primitive polynomial")
    powers = np.empty(n, dtype=np.int32)
    x = 1
    for s in range(n):
        powers[s] = x
        x <<= 1
        if x & q:
            x ^= f
    assert x == 1
    logs = np.empty(q, dtype=np.int32)
    logs[powers] = np.arange(n, dtype=np.int32)
    tr = np.zeros(q, dtype=np.int8)
    for j in range(m):
        e = int(logs[1 << j])
        v = 0
        for _ in range(m):
            v ^= int(powers[e])
            e = (2*e) % n
        assert v in (0, 1)
        tr[1 << j:2 << j] = tr[:1 << j] ^ v
    chars = 1 - 2*tr[powers]
    return f, powers, logs, chars

def graph(nbr, double, theta):
    t, k = len(nbr)-1, nbr.shape[1]
    P = 2 if double else 1
    ds = np.full((P, t+1), -1, dtype=np.int16)
    ds[0,t] = 0
    front = np.array([t])
    i = 0
    while len(front):
        h = (i+1) % P
        reached = np.zeros(t+1, dtype=bool)
        reached[nbr[front].ravel()] = True
        front = np.flatnonzero(reached & (ds[h] < 0))
        ds[h,front] = i+1
        i += 1
    if np.any(ds < 0):
        return "disconnected", None
    d = int(ds.max())
    B, C = [-1]*(d+1), [-1]*(d+1)
    for h in range(P):
        dst = ds[(h+1) % P,nbr]
        src = ds[h,:,None]
        cs = (dst == src-1).sum(axis=1)
        bs = (dst == src+1).sum(axis=1)
        for i0 in np.unique(src):
            i = int(i0)
            loc = ds[h] == i
            c, b = cs[loc], bs[loc]
            if c.min() != c.max() or b.min() != b.max():
                return "not_DR", None
            if C[i] != -1 and (C[i],B[i]) != (c[0],b[0]):
                return "not_DR", None
            C[i], B[i] = int(c[0]), int(b[0])
    u = [F(1)]
    for i in range(d):
        a = k-B[i]-C[i]
        u.append(((theta-a)*u[i] - (C[i]*u[i-1] if i else 0))/B[i])
    assert u[1] == F(theta,k) and (theta-k+C[d])*u[d] == C[d]*u[d-1]
    assert all(x>y for x,y in zip(u,u[1:]))
    R = {i: i*i*(1-u[1])/(1-u[i]) for i in range(d//2+1,d+1)}
    wins = tuple(i for i in R if R[i] == max(R.values()))
    return "DR", (B[:-1], C[1:], u, R, wins)

counts = Counter()
large = []
hits = []
for m in range(2,21):
    n = (1 << m)-1
    f,pw,lg,ch = field(m)
    for k in map(int,divisors(n)):
        if k == 1 or n_order(2,k) != m:
            continue
        t = n//k
        labels = lg.copy()
        labels[0] = 0
        labels %= t
        labels[0] = t
        nbr = np.empty((t+1,k), dtype=np.int32)
        nbr[:t] = labels[pw[:t,None] ^ pw[None,::t]]
        nbr[t] = 0
        periods = ch.reshape(k,t).sum(axis=0)
        for mode,theta in [('double',int(np.abs(periods).max())),
                           ('base',int(periods.max()))]:
            status, data = graph(nbr, mode == 'double', theta)
            counts[mode,status] += 1
            if status != "DR":
                continue
            B,C,u,R,wins = data
            d = len(B)
            if d >= 5:
                large.append((m,k,mode,d,theta,wins))
            gap = lambda i,j: i*i*(1-u[j])-j*j*(1-u[i])
            if not set(wins).intersection((d-1,d)):
                hits.append((m,k,mode,f,theta,B,C,wins,
                             [(i,str(gap(i,d-1)),str(gap(i,d))) for i in wins]))
            if k == 23 and mode == "double":
                print("lead: m,k,f,period histogram,theta,IA =",m,k,hex(f),
                      sorted(Counter(map(int,periods)).items()),theta,B,C)
                print("u =",list(map(str,u)),"R =",{i:str(r) for i,r in R.items()})
                print("signed gaps =",[(i,str(gap(i,d-1)),str(gap(i,d)))
                                       for i in R if i <= d-2])
print("m<=20 counts",dict(counts))
print("DR diameter>=5 (m,k,mode,d,theta,winners)",large)
print("counterexamples",hits)
```
