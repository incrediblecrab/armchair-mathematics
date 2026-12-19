```python
from bisect import bisect_right
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import comb, isqrt, prod
from time import monotonic
import numpy as np

# Standalone finite certificate for the remaining small rows of the global
# extension argument. No rounded weights, real-valued sieve, prime-translate
# exclusions, or assumption about the published unrestricted range.
def two_plus_two(h):
    B = [comb(2*h, j) for j in range(h)]
    target = comb(2*h, h)//2
    table = defaultdict(list)
    table[0].append(())
    for j, b in enumerate(B, 1):
        for t in (-1, 1):
            table[t*b].append((t*j,))
            for i in range(1, j):
                for s in (-1, 1):
                    table[t*b+s*B[i-1]].append((s*i, t*j))
    found = set()
    for x, left in table.items():
        for u in left:
            for v in table.get(target-x, ()):
                a = u+v
                if len({abs(i) for i in a}) == len(a):
                    found.add(tuple(sorted(a, key=abs)))
    return sorted(found)

start = monotonic()
small = {}
for h in range(1, 161):
    sig = two_plus_two(h)
    if sig:
        small[h] = sig
print("Direct integer two-plus-two, h=1..160; all positive rows:", small, flush=True)

limit = 150_000
sieve = bytearray(b'\1')*(limit+1)
sieve[:2] = bytes(2)
for p in range(2, isqrt(limit)+1):
    if sieve[p]:
        sieve[p*p::p] = bytes((limit-p*p)//p+1)
primes = [p for p in range(2, limit+1) if sieve[p]]

@lru_cache(None)
def half(t):
    return tuple(comb(2*t, j) for j in range(t+1))

@lru_cache(maxsize=128)
def triangles(n):
    return np.triu_indices(n)

def columns(h, p, T):
    t = h-p
    assert 0 <= t <= T and 3*T < h and 2*t < p
    c = [v % p for v in half(t)]
    # Aligned physical sites j=0..2T, followed by offsets r=1..T.
    # Lucas: row 2h has base-p digits (2,2t); target is half its center.
    a = [0]*(3*T+2)
    a[:2*t+1] = c+c[-2::-1]
    a[2*T+1:2*T+1+t] = [2*x % p for x in c[:-1][::-1]]
    a[-1] = c[-1]
    return a

def possible(h, ps):
    T = h-ps[-1]
    mod = prod(ps)
    if mod < 2**62:
        x = np.zeros(3*T+2, dtype=np.int64)
        m = 1
        for p in ps:
            a = np.array(columns(h,p,T), dtype=np.int64)
            x += m*(((a-x%p)*pow(m,-1,p)) % p)
            m *= p
        w = np.unique(np.concatenate(([np.int64(0)], x[:-1], (-x[:-1])%m)))
        i,j = triangles(len(w))
        z = (w[i]+w[j]) % m
        z.sort()
        need = (x[-1]-z[::-1]) % m
        ix = np.searchsorted(z, need)
        valid = ix<len(z)
        return bool(np.any(z[ix[valid]] == need[valid]))
    x = [0]*(3*T+2)
    for p in ps:
        E = mod//p * pow(mod//p,-1,p)
        x = [v+E*b for v,b in zip(x, columns(h,p,T))]
    w = list({0} | {s*b % mod for b in x[:-1] for s in (-1,1)})
    z = {(a+b)%mod for i,a in enumerate(w) for b in w[:i+1]}
    return any((x[-1]-v)%mod in z for v in z)

# In this sieve repeated sites are deliberately permitted. A missing
# residue therefore excludes every actual signature, not just distinct
# modular patterns. Small positive controls check that solutions survive.
for h in small:
    for sig in small[h]:
        assert sum((1 if j>0 else -1)*comb(2*h,abs(j)-1) for j in sig)==comb(2*h,h)//2

stats = Counter()
unresolved = []
for h in range(161, limit+1):
    k = bisect_right(primes,h)
    ps = primes[k-6:k][::-1]
    for size in range(2,7):
        if not possible(h,ps[:size]):
            stats[size] += 1
            break
    else:
        unresolved.append(h)
print("Integer CRT, h=161..150000; exclusions by prime count:",dict(sorted(stats.items())),
      "unresolved:",unresolved,"seconds:",round(monotonic()-start,1),flush=True)

# Positive control for the join and the four-moment certificate: enumerate
# the raw compatible prefixes, without using reflection signatures, at m=14.
# Normalize u_7=-1 to quotient by Boolean complementation.
m=14
row=[comb(m,j) for j in range(m+1)]
for w in product((-1,1),repeat=m+2):
    if w[m//2]!=-1 or any(sum(a*b for a,b in zip(row,w[i:])) for i in (0,1)):
        continue
    n=m+1
    S=[k for k,x in enumerate(w) if x==(-1)**k]
    if not 0<len(S)<n+1:
        continue
    if len(S)>8:
        S=[k for k in range(n+1) if k not in S]
    def moments(n,S):
        return tuple(sum((-1)**k*comb(n,k)*(2*k-n)**j for k in S) for j in range(4))
    print("Nonconstant positive control: n, support, M_0..M_3:",n,S,moments(n,S))
    for d in (1,2):
        m0=[]
        for tail in product((0,1),repeat=d):
            U=S+[n+i for i,v in enumerate(tail,1) if v]
            m0.append(moments(n+d,U)[0])
        print("Extended to n =",n+d,"M_0 in lexicographic Boolean tail order:",m0)
```
