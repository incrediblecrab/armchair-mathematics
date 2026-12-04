```python
from collections import Counter
from itertools import islice
from math import gcd
import hashlib
import random
import time
import numpy as np

start = time.monotonic()

def positions(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def rot(x, t, n):
    return ((x << t) & ((1 << n) - 1)) | (x >> (n - t))

def classes(n):
    # For odd n, exactly one side of each complement pair has size < n/2.
    a = [0] * (n + 1)
    def necklaces(t, p, x):
        if t > n:
            if n % p == 0 and x and 2*x.bit_count() < n:
                yield x, p
            return
        c = a[t-p]
        a[t] = c
        yield from necklaces(t+1, p, 2*x+c)
        if c == 0:
            a[t] = 1
            yield from necklaces(t+1, t, 2*x+1)

    units = [m for m in range(1, n) if gcd(n, m) == 1]
    tables = []
    for m in units[1:]:
        tables.append([
            np.array([sum(1 << ((m*(s+j)) % n) for j in positions(x))
                      for x in range(1 << min(8, n-s))], dtype=np.uint32)
            for s in range(0, n, 8)
        ])
    gen = necklaces(1, 1, 0)
    while True:
        batch = list(islice(gen, 65536))
        if not batch:
            break
        r, period = np.array(batch, dtype=np.uint32).T
        stabilizer = np.ones_like(r)
        for tab in tables:
            v = np.zeros_like(r)
            for j, lookup in enumerate(tab):
                v |= lookup[(r >> (8*j)) & 255]
            smallest = v.copy()
            for t in range(1, n):
                np.minimum(smallest, rot(v, t, n), out=smallest)
            stabilizer += smallest == r
            keep = smallest >= r
            r, period, stabilizer = r[keep], period[keep], stabilizer[keep]
        assert np.all(len(units) % stabilizer == 0)
        yield from zip(map(int, r), map(int, 2 * period * (len(units) // stabilizer)))

def full_rank(cols, E, k):
    piv = [0]*k
    for i in positions(E):
        v = cols[i]
        while v:
            j = v.bit_length()-1
            if not piv[j]:
                piv[j] = v
                break
            v ^= piv[j]
        else:
            return False
    return True

def build(n, D, limit=500):
    k, U = D.bit_count(), (1 << n)-1
    masks = [rot(D,t,n) for t in range(n)]
    inc = [[t for t,m in enumerate(masks) if (m >> i) & 1] for i in range(n)]
    M = (1 << (1 << k))-1
    lows = [M // ((1 << (1 << j))+1) for j in range(k)]
    halves = [((1 << (1 << j))-1, 1 << j) for j in reversed(range(k))]
    roots, order = list(positions(D)), list(positions(U ^ D))
    initial, cols0 = [1]*n, [0]*n
    for j,i in enumerate(roots):
        v = cols0[i] = 1 << j
        for t in inc[i]:
            initial[t] |= initial[t] << v

    rng = random.Random((n << n) + D)
    for trial in range(1, limit+1):
        spans, cols = initial.copy(), cols0.copy()
        rng.shuffle(order)
        for i in order:
            forbidden = 0
            for t in inc[i]:
                forbidden |= spans[t]
            a = M ^ forbidden
            if not a:
                break
            target, v = rng.randrange(a.bit_count()), 0
            for mask, h in halves:
                left = a & mask
                c = left.bit_count()
                if target < c:
                    a = left
                else:
                    target -= c
                    a >>= h
                    v += h
            cols[i] = v
            flips = [(1 << j, lows[j]) for j in positions(v)]
            for t in inc[i]:
                s = spans[t]
                for h,l in flips:
                    s = ((s & l) << h) | ((s >> h) & l)
                spans[t] |= s
        else:
            assert all(full_rank(cols, m, k) for m in masks)
            return trial, cols
    return None

def exact_sample(n,D,cols):
    C = [0]
    for j in range(D.bit_count()):
        row = sum(((c >> j) & 1) << i for i,c in enumerate(cols))
        C += [u ^ row for u in C]
    z = Counter(rot(u,t,n) for t in range(n) for u in C)
    assert z[0] == n
    for t in range(n):
        bins = Counter()
        for u,v in z.items():
            bins[u & rot(D,t,n)] += v
        assert len(bins) == len(C) and set(bins.values()) == {n}
    print("sample: n,D,positions,columns,numerator histogram for q=z/n,projection sums checked:",
          n,D,list(positions(D)),cols,sorted(Counter(z.values()).items()),
          n*len(C),flush=True)

for n in (*range(3,18,2), 27):
    digest, failed, hist = hashlib.sha256(), [], Counter()
    covered, seen, hardest, complete = 2, 0, (0,), True
    for D,mass in classes(n):
        seen += mass
        out = build(n,D)
        if out is None:
            failed.append((D,mass))
        else:
            trial,cols = out
            covered += mass
            hist[trial] += 1
            digest.update(repr((n,D,cols)).encode("ascii") + b"\n")
            if trial > hardest[0]:
                hardest = (trial,D,cols)
            if n == 17 and D == 383:
                exact_sample(n,D,cols)
        if time.monotonic()-start > 247:
            complete = False
            break
    if complete:
        assert seen+2 == 1 << n
    print("n,nontrivial classes tested,complete,labeled sets certified,unresolved(mask,mass),"
          "hardest trial and mask,digest,seconds:",n,sum(hist.values())+len(failed),
          complete,covered,failed,hardest[:2],digest.hexdigest(),
          round(time.monotonic()-start,1),flush=True)
    if n == 27 and hardest[0]:
        exact_sample(n,hardest[1],hardest[2])
    if not complete:
        break
```
