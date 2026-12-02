```python
from collections import defaultdict, Counter
from itertools import combinations
import numpy as np
import sympy as sp

# Complete the same sieve for half-order h <= 17. Equal half-orders in
# both pairings force |A|=|D|=k and |B|=|C|=l. Turn 2 covered k=l.
cases = [(k, l) for k in range(3, 9) for l in range(k+1, 14)
         if k+l+1 <= 17]
K = max(l for k, l in cases)
size, ids, stop = [], {}, [0]
groups = defaultdict(list)

def multisets(rem, lo):
    if not rem:
        yield ()
        return
    for i in range(lo, len(size)):
        if size[i] > rem:
            break
        for tail in multisets(rem-size[i], i):
            yield (i,) + tail

for n in range(1, K+1):
    for ch in list(multisets(n-1, 0)):
        i = len(size)
        if ch:
            groups[n, size[ch[-1]]].append((i, ids[ch[:-1]], ch[-1]))
        ids[ch] = i
        size.append(n)
    stop.append(len(size))

groups = {key: np.array(rows, dtype=np.intp).T for key, rows in groups.items()}
m = [stop[n]-stop[n-1] if n else 0 for n in range(K+1)]
assert m[1:] == [1,1,2,4,9,20,48,115,286,719,1842,4766,12486]
rowpairs = {k: np.triu_indices(m[k], 1) for k, l in cases}

def field(r, start):
    t = (start+r-1)//r
    while not sp.isprime(t*r+1):
        t += 1
    p = int(t*r+1)
    primes = tuple(sp.factorint(r))
    for base in range(2, p):
        x = pow(base, t, p)
        if all(pow(x, r//s, p) != 1 for s in primes):
            assert pow(x, r, p) == 1
            return p, x

def profiles(active, p, x):
    top = max(l for k, l in active)
    h = max(k+l+1 for k, l in active)
    assert (h+1)*p*p < 2**63
    w = np.array([0]+[pow((1-pow(x,i,p)) % p, -1, p)
                       for i in range(1,h+1)], dtype=np.int64)
    F = np.zeros((stop[top], top+1), dtype=np.int64)
    F[0,:2] = [w[1], p-1]
    for n in range(2, top+1):
        for b in range(1,n):
            dest, prev, child = groups[n,b]
            # B_new=B_prev F_child; nonconstant coefficients of F are -B.
            U, V = F[prev,:n-b+1], F[child,:b+1]
            out = np.zeros((len(dest), n+1), dtype=np.int64)
            for i in range(1,n-b+1):
                out[:,i:i+b+1] += U[:,i,None]*V
            out %= p
            out[:,0] = (-(out[:,1:] @ w[1:n+1])) % p
            F[dest,:n+1] = out
    return F,w

def halves(k,l,F,w,p):
    A = F[stop[k-1]:stop[k],:k+1]
    B = F[stop[l-1]:stop[l],:l+1]
    W = w[1+np.arange(k+1)[:,None]+np.arange(l+1)]
    return ((A @ W) % p @ B.T) % p

def collisions(k,H,p):
    a,d = rowpairs[k]
    Z = (H[a]-H[d]) % p
    ordered = np.sort(Z, axis=1)
    equal = ordered[:,1:] == ordered[:,:-1]
    for i in np.flatnonzero(np.any(equal,axis=1)):
        for v in np.unique(ordered[i,:-1][equal[i]]):
            for b,c in combinations(map(int,np.flatnonzero(Z[i] == v)),2):
                yield int(a[i]),int(d[i]),b,c

def choose2(n):
    return n*(n-1)//2

# deg(D_h G) <= choose2(h) <= 136 < 480, so phi(r) <= 136
# allows at most four distinct prime divisors and r/phi(r) <= 35/8.
tested, first, twice = Counter(), Counter(), Counter()
samples = []
for r in range(1, choose2(17)*35//8+1):
    phi = int(sp.totient(r))
    active = [(k,l) for k,l in cases if k+l+1 < r and phi <= choose2(k+l+1)]
    if not active:
        continue
    p,x = field(r,10**8)
    F,w = profiles(active,p,x)
    tied = {}
    for k,l in active:
        H = halves(k,l,F,w,p)
        hits = list(collisions(k,H,p))
        tested[k,l] += 1
        if hits:
            first[k,l] += len(hits)
            tied[k,l] = hits
    if tied:
        p2,x2 = field(r,2*10**8)
        J,v = profiles(tied,p2,x2)
        for (k,l), hits in tied.items():
            H = halves(k,l,J,v,p2)
            for a,d,b,c in hits:
                if int(H[a,b]+H[d,c]-H[a,c]-H[d,b]) % p2 == 0:
                    twice[k,l] += 1
                    if len(samples) < 40:
                        samples.append((r,k,l,a,d,b,c))

total = sum(choose2(m[k])*choose2(m[l]) for k,l in cases)
for h in sorted({k+l+1 for k,l in cases}):
    t = [(k,l) for k,l in cases if k+l+1 == h]
    print("h, mixed size pairs, switches, eligible r per pair, first ties, remaining:",
          h,t,sum(choose2(m[k])*choose2(m[l]) for k,l in t),
          tested[t[0]],sum(first[z] for z in t),sum(twice[z] for z in t))
print("Mixed-size switches:",total,"switch/order tests:",
      sum(choose2(m[k])*choose2(m[l])*tested[k,l] for k,l in cases))
print("Two-field survivors (r,k,l,a,d,b,c):",sum(twice.values()),samples)
```
