```python
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import comb
from time import monotonic

start = monotonic()
P = [(p, (-1)**sum(p[i] > p[j] for i in range(5) for j in range(i+1, 5)))
     for p in permutations(range(5)) if all(p[i] >= i-1 for i in range(5))]
assert len(P) == 16

def ribbon(a):
    lam = tuple(sum(x-1 for x in a[i+1:]) for i in range(5))
    return lam, tuple(x+y for x, y in zip(lam, a))

@lru_cache(maxsize=16384)
def terms(a, m):
    lam, nu = ribbon(a)
    out = Counter()
    for p, sign in P:
        d = tuple(sorted((m*(nu[i]-lam[p[i]])+p[i]-i for i in range(5)),
                         reverse=True))
        if d[-1] >= 0:
            out[d] += sign
    return tuple((d, w) for d, w in out.items() if w)

@lru_cache(maxsize=100000)
def lower(h1, h2, h3, h4, d0, d1, d2):
    # Rank 3 has row (s3-v-w,v,w); rank 2 has row (t,s2-t).
    s2 = d0+d1
    s3 = s2+d2
    ans = 0
    for v in range(h3, h2+1):
        tlo = max(v, s2-v, d0, d1)
        k = min(s3-v, s2)-tlo
        lo = max(h4, s3-v-h1)
        hi = min(h3, s3-v-h2, k)
        if lo <= hi:
            # At fixed w there are k-w+1 choices of t.
            ans += (hi-lo+1)*(2*k+2-lo-hi)//2
    return ans

@lru_cache(maxsize=160000)
def kostka(shape, d):
    A, B, C, D = shape
    x, y, z, u, v = d
    if A < x or A+B < x+y or A+B+C < x+y+z:
        return 0
    s4 = x+y+z+u
    ans = 0
    for h4 in range(max(0, D-v), min(D, u)+1):
        for h3 in range(max(D, C-v), min(C, s4-h4-x-y)+1):
            rem = s4-h3-h4
            for h2 in range(max(C, rem-A), min(B, rem-max(B, x))+1):
                ans += lower(rem-h2, h2, h3, h4, x, y, z)
    return ans

def F(a, mu, m):
    if not m:
        return 1
    shape = tuple(m*x for x in mu)
    return sum(w*kostka(shape, d) for d, w in terms(a, m))

def certificate(a, mu, m):
    lam, nu = ribbon(a)
    shape = tuple(m*x for x in mu)
    data = [(d, w, kostka(shape, d)) for d, w in terms(a, m)]
    print("certificate: a,lambda,mu,nu,M =", a, lam, mu, nu, m,
          " (sorted d, signed multiplicity, K) =", data, flush=True)

control = tuple(F((2,)*5, (6,2,1,1), m) for m in range(7))
print("control F(0..6)", control, flush=True)
assert control == tuple(comb(m+2, 2) for m in range(7))

tested = 0
hits = []
for a in product(range(2, 6), repeat=5):
    n = sum(a)
    for b in range(1, n//2+1):
        for c in range(1, min(b, n-2*b-1)+1):
            if b+c <= 3:
                continue
            mu = (n-b-c-1, b, c, 1)
            tested += 1
            if F(a, mu, 1) == 3:
                hits.append((a, mu))
print("2<=a_i<=5: tested, hits =", tested, len(hits),
      "hits by (b,c) =", sorted(Counter(mu[1:3] for a, mu in hits).items()),
      flush=True)

seq = {h:(1,3) for h in hits}
for m in range(2, 7):
    freq = Counter()
    for h in hits:
        if monotonic()-start > 260:
            print("time budget at scale", m, "completed here", dict(freq), flush=True)
            raise SystemExit
        a, mu = h
        f = F(a, mu, m)
        seq[h] += (f,)
        freq[f] += 1
        linear = tuple(2*j+1 for j in range(m+1))
        triangle = tuple(comb(j+2, 2) for j in range(m+1))
        if seq[h] not in (linear, triangle):
            print("MISMATCH", h, seq[h], flush=True)
            certificate(a, mu, 1)
            certificate(a, mu, m)
            raise SystemExit
    print("M =", m, "exact histogram =", dict(sorted(freq.items())), flush=True)

examples = {}
for h, s in seq.items():
    examples.setdefault(s, h)
for s, (a, mu) in examples.items():
    print("example", a, mu, "F(0..6) =", s)
    certificate(a, mu, 1)
    certificate(a, mu, 2)
print("complete", round(monotonic()-start, 2), "seconds")
```
