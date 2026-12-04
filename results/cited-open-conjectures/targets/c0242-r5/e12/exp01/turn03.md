```python
from math import comb
from time import monotonic
from itertools import groupby
from importlib.util import find_spec
from shutil import which
import numpy as np
from sympy import primerange

n, D = 8217, 8214
K = np.arange(4109)
fixed = np.zeros(4109, dtype=bool)
for a, b in [(0,71), (1369,1372), (2738,2741), (4073,4108)]:
    fixed[a:b+1] = True
print("lattice backends:", {s: bool(find_spec(s)) for s in ("flint","fpylll","cypari2")},
      "executables:", {s: which(s) for s in ("fplll","gp","g++")}, flush=True)

def low_row(p):
    u, h = D, K.copy()
    b = np.ones(4109, dtype=np.int64)
    while u:
        u, d = divmod(u, p)
        digit = np.zeros(p, dtype=np.int64)
        digit[0] = 1
        for j in range(1, d+1):
            digit[j] = int(digit[j-1])*(d-j+1)*pow(j, -1, p) % p
        b = b * digit[h % p] % p
        h //= p
    b[1::2] = (-b[1::2]) % p
    return np.pad(b.astype(np.int16), (3,0))

primes = list(reversed(list(primerange(2,D+1))))
rows = [low_row(p) for p in primes]
present = np.stack([np.logical_or.reduce([b[t:t+4109] != 0 for t in range(4)])
                    for b in rows])
counts = present[:, ~fixed].sum(axis=1)
last = np.full(len(primes), -1)

one = 0x0001000100010001
guard = np.uint64(one << 14)
def pack(c):
    return np.uint64(sum(int(v) << (16*j) for j,v in enumerate(c)))
def addmod(x,y,P):
    z = x + y
    flag = (z + (guard-P)) & guard
    return z - ((flag - (flag >> np.uint64(14))) & P)
def sums(cols,P):
    a = np.empty(1 << len(cols), dtype=np.uint64)
    a[0] = 0
    for j,c in enumerate(cols):
        h = 1 << j
        a[h:2*h] = addmod(a[:h],c,P)
    return a

def force(j, inds):
    p, b = primes[j], rows[j]
    m, P = len(inds), np.uint64(primes[j]*one)
    col = b[inds[:,None]+[3,2,1,0]].astype(np.int64)
    pos = [pack(c) for c in col]
    neg = [pack((-c[::-1])%p) for c in col]
    for mask in (0, (1<<m)-1, ((1<<m)-1)//3):
        q = np.uint64(0)
        sel = [i for i in range(m) if mask>>i & 1]
        for i in sel:
            q = addmod(q, pos[i], P)
        assert q == pack(col[sel].sum(axis=0)%p)
    keys = sums(pos,P)
    keys.sort()
    h = min(m,18)
    bottom, top = sums(neg[:h],P), sums(neg[h:],P)
    possible = hits = 0
    for i,offset in enumerate(top):
        query = addmod(bottom, offset, P)
        order = np.argsort(query, kind="stable")
        sq = query[order]
        loc = keys.searchsorted(sq)
        ok = keys[np.minimum(loc,len(keys)-1)] == sq
        if ok.any():
            hits += int(ok.sum())
            possible |= (i << h) | int(np.bitwise_or.reduce(order[ok]))
    assert hits >= 1
    # A right-half mask is feasible iff its reflection is feasible on the left.
    return inds[[not (possible>>i & 1) for i in range(m)]], hits

tic = monotonic()
history = []
while monotonic()-tic < 215:
    avail = np.flatnonzero((counts > 0) & (counts <= 25) & (counts != last))
    if not len(avail):
        break
    j = int(avail[np.argmin(counts[avail])])
    inds = K[present[j] & ~fixed]
    last[j] = len(inds)
    remove, hits = force(j, inds)
    history.append((primes[j],len(inds),len(remove),hits))
    if len(remove):
        fixed[remove] = True
        counts -= present[:, remove].sum(axis=1)
    if len(history)<=12 or len(inds)>=20 or len(history)%50==0:
        print("prime/free pairs/zero pairs/feasible half masks",history[-1],
              "elapsed",round(monotonic()-tic,1),flush=True)

intervals = [(g[0],g[-1]) for _,grp in groupby(enumerate(map(int,K[fixed])),
             lambda z:z[1]-z[0]) for g in [[v for _,v in grp]]]
print("joins",len(history),"fixed pairs",int(fixed.sum()),"intervals",intervals)
print("cheapest remaining",sorted((int(c),p) for c,p,q in zip(counts,primes,last)
                                  if c>0 and c != q)[:24])
```
