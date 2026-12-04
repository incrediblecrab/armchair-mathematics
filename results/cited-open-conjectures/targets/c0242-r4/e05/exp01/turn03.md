```python
from bisect import bisect_right
from collections import Counter
from functools import lru_cache
from math import comb, isqrt
from time import monotonic
import numpy as np

# For h=p+t, p>2t, Lucas reduces the normalized signature equation to
# sum_{j=0}^{2t} C(2t,j) T_j + 2 sum_{r=1}^t C(2t,t-r) T_{h-r}
# = C(2t,t) mod p. All other sites are invisible to this prime.
# Intersect several such constraints on the SAME four signed sites.
def primes_to(n):
    v = bytearray(b'\1')*(n+1)
    v[:2] = b'\0\0'
    for k in range(2, isqrt(n)+1):
        if v[k]:
            v[k*k::k] = bytes((n-k*k)//k+1)
    return [k for k in range(2,n+1) if v[k]]

@lru_cache(None)
def binrow(t):
    return tuple(comb(2*t,j) for j in range(2*t+1))

@lru_cache(maxsize=24)
def triangular(n):
    return np.triu_indices(n)

def local_eq(h,p,T):
    t = h-p
    row = binrow(t)
    a = np.zeros(3*T+2, dtype=np.int64)
    a[:2*t+1] = [x % p for x in row]
    a[2*T+1:2*T+1+t] = [2*(row[t-r] % p) % p for r in range(1,t+1)]
    a[-1] = row[t] % p
    return a

def sorted_pairs(w,mod):
    w = np.unique(np.concatenate(([np.int64(0)], w, (-w)%mod)))
    i,j = triangular(len(w))
    z = w[i]+w[j]
    z[z>=mod] -= mod
    z.sort()
    return z

def crt_screen(h, primes):
    T = h-primes[-1]
    assert 3*T < h and primes[-1]>2*T
    modulus = 1
    x = np.zeros(3*T+2, dtype=np.int64)
    for p in primes:
        a = local_eq(h,p,T)
        c = ((a - x%p)*pow(modulus,-1,p)) % p
        assert modulus*p < 2**62
        x += modulus*c
        modulus *= p
    z = sorted_pairs(x[:-1],modulus)
    keys = (x[-1]-z[::-1]) % modulus
    j = np.searchsorted(z,keys)
    ok = j < len(z)
    return bool(np.any(z[j[ok]] == keys[ok]))

def projected_screen(h,primes):
    # Exact one-sided sieve when the CRT product exceeds int64. If a signed
    # relation exists mod every p, the corresponding rational sum of residues
    # divided by p is integral. Flooring at precision Q costs <5 per prime.
    Q = 1 << 56
    T = h-primes[-1]
    assert 3*T < h and primes[-1]>2*T
    x = np.zeros(3*T+2,dtype=np.int64)
    for p in primes:
        a = local_eq(h,p,T)
        coeff = 1 + (0x9E3779B97F4A7C15 ^ (p*0xBF58476D1CE4E5B9)) % (p-1)
        v = (a*coeff)%p
        x = (x + v*(Q//p) + (v*(Q%p))//p) % Q
    z = sorted_pairs(x[:-1],Q)
    err = 5*len(primes)
    # Search a cyclic interval of length 2*err starting at each lower bound.
    lo = (x[-1]-z[::-1]-err)%Q
    j = np.searchsorted(z,lo)
    return bool(np.any((z[j%len(z)]-lo)%Q <= 2*err))

limit = 150_000
P = primes_to(limit)
for h in (211,257,1000,4096,10007,65536):
    k = bisect_right(P,h)
    ps = P[k-3:k][::-1]
    T = h-ps[-1]
    for p in ps:
        a = local_eq(h,p,T)
        def read(j):
            if j <= 2*T:
                return int(a[j])
            if h-j <= T:
                return int(a[2*T+h-j])
            return 0
        sites = {0,1,2*T,2*T+1,h-T-1,h-T,h-1}
        assert all(read(j) == comb(2*h,j)%p for j in sites)
        assert a[-1] == (comb(2*h,h)//2)%p
    assert not crt_screen(h,ps) or projected_screen(h,ps)

stats = Counter()
survivors = []
start = monotonic()
last = 12288
for h in range(12289,limit+1):
    if monotonic()-start > 240:
        break
    k = bisect_right(P,h)
    ps = P[k-8:k][::-1]
    if not crt_screen(h,ps[:2]):
        stats["excluded by 2 primes"] += 1
    elif not crt_screen(h,ps[:3]):
        stats["excluded by third prime"] += 1
    elif not projected_screen(h,ps[:5]):
        stats["excluded by 5-prime sieve"] += 1
    elif not projected_screen(h,ps):
        stats["excluded by 8-prime sieve"] += 1
    else:
        survivors.append(h)
    last = h
    if h%20000==0:
        print("h through",h,"survivors",len(survivors),
              "seconds",round(monotonic()-start,1),flush=True)
print("SPARSE both-window search, even m from 24578 through",2*last,
      "inclusive; rows certified to have no first-window signature:",sum(stats.values()))
print("counts:",dict(stats),"unresolved h (m=2h):",survivors,
      "seconds",round(monotonic()-start,1))
```
