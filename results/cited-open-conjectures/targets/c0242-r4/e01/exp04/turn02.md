```python
from array import array
from itertools import combinations, groupby
from math import comb
import numpy as np

# At the prescribed square-family endpoint c, P1=0. Thus the first
# moment requires the other two signed P1 contributions to be negatives.
# Find every such pair with a lossless two-prime sieve, then test over Z.
primes = (1000000007, 1000000009)
M = primes[0]*primes[1]
tmax = 900
Nmax = 4*tmax*tmax

def invfacts(p):
    assert Nmax < p
    f = 1
    for i in range(2, Nmax+1):
        f = f*i % p
    tab = array("I", [0])*(Nmax+1)
    tab[Nmax] = pow(f, -1, p)
    for i in range(Nmax, 0, -1):
        tab[i-1] = tab[i]*i % p
    return np.frombuffer(tab, dtype=np.uint32)

tabs = [invfacts(p) for p in primes]

def raw(N, ds):
    n = N-1
    left = {k for d in ds for k in (d-1, d)}
    supp = left | {n-k for k in left}
    assert len(supp) == 12 < N
    terms = [(k, (-1)**k*comb(n,k)) for k in supp]
    return [sum(w*k**j for k,w in terms) for j in range(5)]

def search(t):
    N = 4*t*t
    h, c = N//2, N//2-t
    X = (N-2*np.arange(1,h,dtype=np.int64))**2-N
    code = np.zeros(h-1,dtype=np.int64)
    for p, other, tab in zip(primes, reversed(primes), tabs):
        # Drop the common invertible factor N! in each field.
        r = np.multiply(tab[1:h], tab[N-1:h:-1], dtype=np.int64) % p
        r = r*(X % p) % p
        r[::2] *= -1  # d starts at 1
        code += other*r
    # The encoding is additive and injective on the two residue fields.
    code = (code + M//2) % M - M//2
    assert code[c-1] == 0
    key = np.abs(code)
    ix = np.argsort(key, kind="stable")
    sk = key[ix]
    ties = np.flatnonzero(sk[:-1] == sk[1:]).tolist()
    modpairs = []
    for _, g in groupby(enumerate(ties), lambda e:e[1]-e[0]):
        run = [j for _,j in g]
        for i,j in combinations(ix[run[0]:run[-1]+2].tolist(),2):
            a,b = sorted((i+1,j+1))
            if code[i] == -code[j] and min(b-a,abs(a-c),abs(b-c)) >= 2:
                modpairs.append((a,b))

    first, hits = [], []
    for a,b in modpairs:
        # Divide by C(N,a)/C(b,b-a) and by the sign at a.
        gap = b-a
        u, v = comb(b,gap), (-1)**gap*comb(N-a,gap)
        if u*int(X[a-1]) + v*int(X[b-1]) != 0:
            continue
        first.append((a,b))
        ds = tuple(sorted((a,b,c)))
        # Under the first-moment equation, P3 can be replaced by X^2-H.
        H = 2*N*(N-1)
        p,tab = primes[0],tabs[0]
        residue = sum((-1)**d * int(tab[d])*int(tab[N-d]) *
                      (int(X[d-1])**2-H) for d in ds) % p
        if residue:
            continue
        S3 = sum((-1)**d * comb(N,d) * (int(X[d-1])**2-H) for d in ds)
        if S3 == 0:
            cert = raw(N,ds)
            assert cert == [0]*5
            hits.append((N-1, ds, cert))
    return modpairs, first, hits

# Verify that the sieve returns every exact first-moment match on small grids.
for t in range(2,8):
    N, c = 4*t*t, 2*t*t-t
    v = [(-1)**d*comb(N,d)*((N-2*d)**2-N) for d in range(N//2)]
    brute = {(a,b) for a,b in combinations(range(1,N//2),2)
             if min(b-a,abs(a-c),abs(b-c)) >= 2 and v[a]+v[b] == 0}
    assert set(search(t)[1]) == brute

tot = [0]*5
examples = []
for t in range(48,tmax+1,3):
    modpairs,first,hits = search(t)
    h = 2*t*t
    c = h-t
    # Count unordered disjoint endpoint pairs excluding c and its neighbors.
    left, right = c-2, h-c-2
    pairs = comb(left+right,2) - (left-1) - (right-1)
    for j,x in enumerate((h-1,pairs,len(modpairs),len(first),len(hits))):
        tot[j] += x
    examples.extend((t,a,b,c) for a,b in first[:max(0,8-len(examples))])
    for hit in hits:
        print("COUNTEREXAMPLE n, endpoints, raw m0..m4:",hit,flush=True)
print("Square family: every multiple of 3 in [48,900]; n range:",
      (4*48**2-1,4*tmax**2-1))
print("Counts [endpoint positions, admissible anchored triples,"
      " modular P1 matches, exact P1 matches, exact joint zeros]:",tot)
print("First exact P1 examples (t,a,b,c):",examples)
```
