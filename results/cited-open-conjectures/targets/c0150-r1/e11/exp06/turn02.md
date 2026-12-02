```python
from itertools import combinations
from collections import Counter
import numpy as np
import sympy as sp

# Same bridge switch, now allowing any four rooted limbs of the same order k<=8.
K = 8
children = []
order = []
types = [[] for _ in range(K+1)]
def multisets(rem, lo):
    if rem == 0:
        yield ()
        return
    for i in range(lo, len(order)):
        if order[i] > rem:
            break
        for tail in multisets(rem-order[i], i):
            yield (i,) + tail

for k in range(1, K+1):
    level = list(multisets(k-1, 0))
    for ch in level:
        types[k].append(len(children))
        order.append(k)
        children.append(ch)
assert [len(t) for t in types[1:]] == [1,1,2,4,9,20,48,115]

def primitive(r, start):
    t = (start+r-1)//r
    while not sp.isprime(t*r+1):
        t += 1
    p = int(t*r+1)
    primes = list(sp.factorint(r))
    for b in range(2, p):
        x = pow(b, t, p)
        if all(pow(x, r//l, p) != 1 for l in primes):
            assert pow(x,r,p) == 1
            return p,x

def half_matrix(k, p, x):
    # F_U(z)=S_U-B_U(z), where B_U(q^c) conditions on root color c.
    h = 2*k+1
    w = [0]+[pow((1-pow(x,i,p))%p, -1, p) for i in range(1,h+1)]
    F = []
    for i,ch in enumerate(children):
        if order[i] > k:
            break
        b = np.array([0,1], dtype=np.int64)
        for t in ch:
            b = np.convolve(b,F[t]) % p
        s = int(b @ w[:len(b)]) % p
        f = (-b) % p
        f[0] = s
        F.append(f)
    M = np.stack([F[t] for t in types[k]])
    W = np.array([[w[1+i+j] for j in range(k+1)] for i in range(k+1)])
    assert (k+1)*p*p < 2**63
    return (((M @ W) % p) @ M.T) % p

def collisions(H, p):
    # G = (H[a,b]-H[d,b]) - (H[a,c]-H[d,c]).
    # Order each pair and identify the switch with its transpose.
    m = len(H)
    a,d = np.triu_indices(m,1)
    Z = (H[a]-H[d]) % p
    idx = np.argsort(Z,axis=1)
    val = np.take_along_axis(Z,idx,axis=1)
    rows = np.flatnonzero(np.any(val[:,1:]==val[:,:-1],axis=1))
    hits = set()
    for i in rows:
        u,v = int(a[i]),int(d[i])
        splits = np.flatnonzero(val[i,1:] != val[i,:-1])+1
        for group in np.split(idx[i],splits):
            if len(group) < 2:
                continue
            for b,c in combinations(sorted(map(int,group)),2):
                if (u,v) <= (b,c):
                    hits.add((u,v,b,c))
    return hits

for k in range(3,K+1):
    h = 2*k+1
    degree = h*(h-1)//2
    m = len(types[k])
    u = m*(m-1)//2
    p0 = 998244353
    zero_test = collisions(half_matrix(k,p0,3),p0)
    # phi(r)<=degree<480 implies <=4 distinct prime divisors, r/phi(r)<=35/8.
    R = [r for r in range(h+1, degree*35//8+1) if sp.totient(r)<=degree]
    first = Counter()
    hits = []
    for r in R:
        p,x = primitive(r,100000000)
        H = half_matrix(k,p,x)
        tied = collisions(H,p)
        if tied:
            first[r] = len(tied)
            p2,x2 = primitive(r,200000000)
            J = half_matrix(k,p2,x2)
            for a,d,b,c in sorted(tied):
                if int(J[a,b]+J[d,c]-J[a,c]-J[d,b]) % p2 == 0:
                    hits.append((r,a,d,b,c))
    print("k, shapes, switch comparisons, eligible r:",k,m,u*(u+1)//2,len(R))
    print("generic ties at 3:",len(zero_test), sorted(zero_test)[:10])
    print("first-root ties:",sum(first.values()), "two-field ties:",len(hits),
          "by r:",dict(Counter(t[0] for t in hits)))
    print("survivors (r,a,d,b,c), zero-based IDs within size:",hits[:60],flush=True)
```
