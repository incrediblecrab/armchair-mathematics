```python
import hashlib, math, random, time
from collections import Counter
import numpy as np

start = time.monotonic()
pending18 = [21847,21853,21973,38491,38603,12743,13003,20935,21325,
             21845,37579,45787,87383,20821,37451,29647,30167,46031,
             46811,47851,87511,112351,63455,96223,112607,114431,129023]

def rotate(x, t, n):
    return ((x << t) & ((1 << n)-1)) | (x >> (n-t))

def positions(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def rank(values):
    piv = {}
    for x in values:
        while x:
            j = x.bit_length()-1
            if j not in piv:
                piv[j] = x
                break
            x ^= piv[j]
    return len(piv)

def build(n, D, maxtries=300):
    U = (1 << n)-1
    E = D if D.bit_count() <= n//2 else U ^ D
    k = E.bit_count()
    es = [rotate(E,t,n) for t in range(n)]
    inc = [[t for t,e in enumerate(es) if e >> i & 1] for i in range(n)]
    M = (1 << (1 << k))-1
    low = [M // ((1 << (1 << j))+1) for j in range(k)]
    roots, outside = list(positions(E)), list(positions(U ^ E))
    initial = [1]*n
    cols0 = [0]*n
    for j,i in enumerate(roots):
        v = cols0[i] = 1 << j
        for t in inc[i]:
            initial[t] |= initial[t] << v
    rng = random.Random((n << n) + D)
    for trial in range(1, maxtries+1):
        spans, cols = initial.copy(), cols0.copy()
        rng.shuffle(outside)
        for i in outside:
            forbidden = 0
            for t in inc[i]:
                forbidden |= spans[t]
            allowed = M ^ forbidden
            if not allowed:
                break
            # Select a uniformly random allowed column, without rejection.
            a, offset, target = allowed, 0, rng.randrange(allowed.bit_count())
            for j in reversed(range(k)):
                half = 1 << j
                left = a & ((1 << half)-1)
                count = left.bit_count()
                if target < count:
                    a = left
                else:
                    target -= count
                    offset += half
                    a >>= half
            v = cols[i] = offset
            for t in inc[i]:
                s = spans[t]
                for j in positions(v):
                    h = 1 << j
                    s = ((s & low[j]) << h) | ((s >> h) & low[j])
                spans[t] |= s
        else:
            assert all(rank(cols[i] for i in positions(e)) == k for e in es)
            if E != D:
                # Take the orthogonal complement, using the identity on E.
                free = list(positions(D))
                cc = [0]*n
                for j,i in enumerate(free):
                    cc[i] = 1 << j
                for j,i in enumerate(roots):
                    cc[i] = sum(((cols[f] >> j) & 1) << l for l,f in enumerate(free))
                cols = cc
            d = D.bit_count()
            assert all(rank(cols[i] for i in positions(rotate(D,t,n))) == d
                       for t in range(n))
            return trial, cols
    return None, None

def orbit_setup(n):
    w = np.arange(1 << n, dtype=np.int32)
    canon = w.copy()
    for t in range(1,n):
        canon = np.minimum(canon, rotate(w,t,n))
    reps, oid, lengths = np.unique(canon, return_inverse=True, return_counts=True)
    return w, canon, reps, oid.ravel(), lengths

def audit(n,D,cols,w,reps,oid,lengths):
    d = D.bit_count()
    C = np.zeros(1 << d, dtype=np.int32)
    for j in range(d):
        r = sum(((c >> j) & 1) << i for i,c in enumerate(cols))
        C[1<<j:1<<(j+1)] = C[:1<<j] ^ r
    # q(u) is the fraction of rotated row spaces containing u.
    z = np.bincount(oid[C], minlength=len(reps)) * (n // lengths)
    assert z[0] == n and z.min() >= 0 and z.max() <= n
    pat = np.zeros_like(w)
    for j,i in enumerate(positions(D)):
        pat |= ((w >> i) & 1) << j
    bins = np.zeros(1 << d, dtype=np.int64)
    np.add.at(bins, pat, z[oid])
    assert np.all(bins == n)
    return int(np.count_nonzero(z)), hashlib.sha256(z.astype('<i8').tobytes()).hexdigest()

for n in (18,19):
    w, canon, reps, oid, lengths = orbit_setup(n)
    if n == 18:
        cases = sorted(pending18, key=lambda x:(x.bit_count(),x))
    else:
        best = reps.copy()
        for a in range(2,n):
            if math.gcd(a,n) != 1:
                continue
            image = np.zeros_like(reps)
            for i in range(n):
                image |= ((reps >> i) & 1) << ((a*i) % n)
            best = np.minimum(best, canon[image])
        cases = sorted(map(int,reps[(best == reps) & (reps > 0) & (reps < (1<<n)-1)]),
                       key=lambda x:(x.bit_count(),x))
    successes, failed, trials = Counter(), [], Counter()
    digest = hashlib.sha256()
    for j,D in enumerate(cases):
        tries, cols = build(n,D)
        if cols is None:
            failed.append(D)
        else:
            d = D.bit_count()
            successes[d] += 1
            trials[tries] += 1
            digest.update(repr((n,D,cols)).encode("ascii") + b"\n")
            if n == 18 or (d in (9,10) and successes[d] == 3):
                support, h = audit(n,D,cols,w,reps,oid,lengths)
                if D in (21847,21845) or n == 19:
                    print("n,D,d,columns,positive rotation orbits,weight numerator digest:",
                          n,D,d,cols,support,h,flush=True)
        if time.monotonic()-start > 245:
            break
    print("n,processed,total,verified by d,unresolved,maximum successful trial,seconds,digest:",
          n,j+1,len(cases),dict(sorted(successes.items())),failed,max(trials,default=0),
          round(time.monotonic()-start,1),digest.hexdigest(),flush=True)
    if time.monotonic()-start > 245:
        break
```
