```python
import hashlib, math, random, time
from collections import Counter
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
    # Generate one minimum word per rotation orbit, with its exact period.
    a = [0] * (n + 1)
    def necklaces(t, p, x):
        if t > n:
            if n % p == 0:
                yield x, p
            return
        b = a[t-p]
        a[t] = b
        yield from necklaces(t+1, p, 2*x+b)
        if b == 0:
            a[t] = 1
            yield from necklaces(t+1, t, 2*x+1)
    arr = np.fromiter(necklaces(1, 1, 0), dtype=[("x","<u4"),("p","u1")])
    r = arr["x"].copy()
    U = (1 << n) - 1
    best = r.copy()
    for b in range(1, n):
        if math.gcd(b,n) != 1:
            continue
        v = np.zeros_like(r)
        for i in range(n):
            v |= ((r >> i) & 1) << ((b*i) % n)
        for _ in range(n):
            np.minimum(best, v, out=best)
            np.minimum(best, U ^ v, out=best)
            v = ((v << 1) & U) | (v >> (n-1))
    keys, inv = np.unique(best, return_inverse=True)
    mass = np.zeros(len(keys), dtype=np.int64)
    np.add.at(mass, inv.ravel(), arr["p"])
    assert int(mass.sum()) == 1 << n and keys[0] == 0 and mass[0] == 2
    return list(zip(map(int,keys[1:]),map(int,mass[1:])))

def rank_ok(cols, mask, k):
    piv = [0]*k
    for i in positions(mask):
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

def build(n,D,limit=250):
    U = (1 << n)-1
    E = D if 2*D.bit_count() <= n else U ^ D
    k = E.bit_count()
    roots, outside = list(positions(E)), list(positions(U ^ E))
    masks = [rot(E,t,n) for t in range(n)]
    inc = [[t for t,m in enumerate(masks) if (m >> i) & 1] for i in range(n)]
    M = (1 << (1 << k))-1
    low = [M // ((1 << (1 << j))+1) for j in range(k)]
    init, cols0 = [1]*n, [0]*n
    for j,i in enumerate(roots):
        v = cols0[i] = 1 << j
        for t in inc[i]:
            init[t] |= init[t] << v
    rng = random.Random((n << n) + D)
    for trial in range(1,limit+1):
        spans, cols = init.copy(), cols0.copy()
        rng.shuffle(outside)
        for i in outside:
            forbidden = 0
            for t in inc[i]:
                forbidden |= spans[t]
            a = M ^ forbidden
            if not a:
                break
            target, v = rng.randrange(a.bit_count()), 0
            for j in reversed(range(k)):
                h = 1 << j
                left = a & ((1 << h)-1)
                c = left.bit_count()
                if target < c:
                    a = left
                else:
                    target -= c
                    a >>= h
                    v += h
            cols[i] = v
            flips = [(1 << j,low[j]) for j in positions(v)]
            for t in inc[i]:
                s = spans[t]
                for h,l in flips:
                    s = ((s & l) << h) | ((s >> h) & l)
                spans[t] |= s
        else:
            assert all(rank_ok(cols,m,k) for m in masks)
            # Verify the dual explicitly. The identity columns on roots
            # give a nullspace basis with identity on the free positions.
            free = list(positions(U ^ E))
            dual = [0]*n
            for j,i in enumerate(free):
                dual[i] = 1 << j
            for j,i in enumerate(roots):
                dual[i] = sum(((cols[f] >> j) & 1) << l for l,f in enumerate(free))
            assert all(rank_ok(dual,U ^ m,n-k) for m in masks)
            return trial,E,cols
    return None

def audit(n,E,cols):
    rows = [sum(((c >> j) & 1) << i for i,c in enumerate(cols))
            for j in range(E.bit_count())]
    C = [0]
    for row in rows:
        C += [u ^ row for u in C]
    # Explicit numerator n*q(u) for each u in the union of rotated codes.
    z = Counter(rot(u,t,n) for t in range(n) for u in C)
    bins = Counter()
    for u,num in z.items():
        bins[u & E] += num
    assert z[0] == n and len(bins) == len(C) and set(bins.values()) == {n}
    return len(z), len(bins)

for n in (20,21,22,23,24):
    cases = classes(n)
    print("n, nontrivial affine/complement classes:",n,len(cases),flush=True)
    digest, trials, failed = hashlib.sha256(),Counter(),[]
    covered, samples = 2,0
    for j,(D,mass) in enumerate(cases,1):
        out = build(n,D)
        if out is None:
            failed.append(D)
        else:
            tries,E,cols = out
            trials[tries] += 1
            covered += mass
            digest.update(repr((n,D,E,cols)).encode("ascii") + b"\n")
            if E.bit_count() == n//2:
                samples += 1
                if samples == 4:
                    print("sample n,E,columns,(positive vectors,projection bins):",
                          n,E,cols,audit(n,E,cols),flush=True)
        if time.monotonic()-start > 235:
            break
    print("n,processed,total,labeled D certified incl trivial,max trial,unresolved,digest,seconds:",
          n,j,len(cases),covered,max(trials,default=0),failed,digest.hexdigest(),
          round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start > 235:
        break
```
