```python
from math import comb, gcd, isqrt, prod
from collections import Counter
from sympy import factorint

def hits(N, q, a):
    return [i for i in range(N)
            if (t := a+i*q) >= 0 and isqrt(t)**2 == t]

def expected_pairs(d, primes):
    # For U*W=d*q/4, each prime dividing q must go wholly to one
    # side. Swapping the sides has no fixed point since x=W-U is odd.
    while any(d % p == 0 for p in primes):
        for p in primes:
            if d % p == 0:
                d //= p
    return (1 << (len(primes)-1)) * prod(j+1 for j in factorint(d).values())

def audit100():
    N = 100
    primes = (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53)
    q = 4*prod(primes)
    H = isqrt(99*q//256)
    tables = []
    for p in (59,61,67,71,73,79,83,89,97,101,103,107):
        qr = {j*j % p for j in range(p)}
        tables.append((p, [sum(1 << e for e in range(1,99)
                              if (r*r+e*q) % p in qr)
                           for r in range(p)]))

    endpoint, moments = Counter(), Counter()
    bestn = exact = short_triples = 0
    witness = None
    for d in range(1,N):
        M = d*q//4
        cap = isqrt(M-1)
        fac = dict.fromkeys(primes,1)
        for p,j in factorint(d).items():
            fac[p] = fac.get(p,0)+j
        us = [1]
        for p,j in fac.items():
            choices = (p**j,) if p in primes else tuple(p**h for h in range(1,j+1))
            us += [v*t for t in choices for v in us if v*t <= cap]
        assert len(us) == expected_pairs(d,primes)

        for U in us:
            W = M//U
            x, z = W-U, W+U
            xx = x*x
            assert gcd(x,q) == 1 and z*z-xx == d*q
            mask = (1 << d)-2
            for p,table in tables:
                mask &= table[x % p]
                if not mask:
                    break
            mid = []
            while mask:
                bit = mask & -mask
                mask -= bit
                e = bit.bit_length()-1
                t = xx+e*q
                y = isqrt(t)
                exact += 1
                if y*y == t:
                    assert x < y < z and gcd(y,q) == 1 and y*y-xx == e*q
                    mid.append(e)
            n = len(mid)+2
            endpoint[n] += 1
            if U <= H:
                short_triples += len(mid)
            # Every k-subset of hits has unique endpoints and can be
            # placed in exactly N-d length-N windows, including negative starts.
            for k in range(2,n+1):
                moments[k] += (N-d)*comb(n-2,k-2)
            if n > bestn or (n == bestn and xx < witness[0]):
                bestn, witness = n, (xx,[0,*mid,d])

    windows = {}
    for k in range(bestn,1,-1):
        windows[k] = moments[k]-sum(comb(j,k)*v for j,v in windows.items())
    assert all(v >= 0 for v in windows.values()) and short_triples == 0
    a, idx = witness
    assert hits(N,q,a) == idx
    print("N=100 q:", q, "all pairs:", sum(endpoint.values()),
          "exact interior tests:", exact, "short triples:", short_triples)
    print("endpoint histogram:", sorted(endpoint.items()),
          "distinct starts by exact hit count (>=2):", sorted(windows.items()))
    print("primitive maximum, witness a, indices, roots:",
          bestn, a, idx, [isqrt(a+i*q) for i in idx], flush=True)

audit100()

# The N=222 endpoint audit found no middle hit at any of the seven
# moduli. Hence every placement of a pair is a distinct two-hit start.
primes222 = (2,3,5,7,11,13,17,19,23)
by_d = [expected_pairs(d,primes222) for d in range(1,222)]
assert sum(by_d) == 78592
print("N=222, each k=10..16: pairs, distinct starts with exactly two hits:",
      sum(by_d), sum((221-i)*v for i,v in enumerate(by_d)))
```
