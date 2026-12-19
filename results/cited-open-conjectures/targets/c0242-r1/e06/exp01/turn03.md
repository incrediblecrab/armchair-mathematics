```python
from bisect import bisect_right
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb, prod
from sympy import primerange

lo, hi = 8193, 16384
primes = list(primerange(2, hi + 1))
words = [tuple(map(int, s)) for s in ("001", "0011", "000111")]
bases = [(p, b) for p in words for b in range(len(p) if len(p) % 2 else len(p)//2)]

@lru_cache(None)
def signed_row(s):
    return [(-1)**t * comb(s, t) for t in range(s + 1)]

def folded_weights(n, anti, ps, lam):
    j = 0 if anti else n % 2
    m = prod(ps)
    H = n - min(ps) + 1
    assert H <= n//2 and min(ps) > n//2
    w = [0]*H
    for p in ps:
        s = n - p
        e = (m//p)*pow(m//p, -1, p)
        for t, z in enumerate(signed_row(s)):
            x = s - 2*t
            w[t] += e*((z*x**j*(1 + lam*x*x)) % p)
    return [z % m for z in w], m

def ordered(w, m, anti, p, base):
    # Empty intervals are allowed in the projected prefix, as required
    # when both endpoints of a nonempty interval are clipped to H.
    H, h = len(w), len(p)
    bit = [p[(t+base) % h] for t in range(H)]
    T = sum((2*v-anti)*z for v, z in zip(bit, w)) % m
    if T == 0:
        return True
    events = []
    end = {0: 0}
    for q in range(1, h):
        at, val = [0], [0]
        for t, z in enumerate(w):
            diff = (2*(p[(t+base+q) % h]-bit[t])*z) % m
            if diff:
                at.append(t+1)
                val.append((val[-1]+diff) % m)
        events.append((at, val))
        for i in range(1, len(at)):
            b, v = at[i], val[i]
            for u in val[:i]:
                key = (v-u) % m
                if b < end.get(key, H+1):
                    end[key] = b
    if (-T) % m in end:
        return True
    for at, val in events:
        for i in range(len(at)-1):
            # The last possible c on this constant stretch of the prefix
            # is at[i+1]-1; retaining the earliest b loses no ordered match.
            c, v = at[i+1]-1, val[i]-T
            for u in val[i+1:]:
                if end.get((v-u) % m, H+1) <= c:
                    return True
    return False

def brute(w, m, anti, p, base):
    H, h = len(w), len(p)
    for a,b,c,d in combinations_with_replacement(range(H+1), 4):
        for q in range(h):
            for r in range(h):
                if not sum(z*(2*p[(t+base+(q if a<=t<b else r if c<=t<d else 0)) % h]-anti)
                           for t,z in enumerate(w)) % m:
                    return True
    return False

audit = Counter()
for w in ([2,0,9,7,3,4], [3,0,5,0,1,7,2], [6,4,0,8,2,0,9]):
    for m in (11, 101):
        for anti in (0,1):
            for p,b in bases:
                actual = brute(w,m,anti,p,b)
                assert actual == ordered(w,m,anti,p,b)
                audit[actual] += 1
print("brute cross-check, negatives and positives", dict(audit), flush=True)

# Try the first active moment alone before the two-moment projection.
# Include prime-adjacent sizes too, so any first-moment result has no gaps.
rounds = [(3,0), (5,0), (8,0), (12,0), (5,7919), (8,7919), (12,7919)]
hist, first_left, final_left = Counter(), Counter(), []
target_left = []
for n in range(lo, hi+1):
    i = bisect_right(primes, n)
    for anti in range(1+n%2):
        rule = "complement" if anti else "odd mirror" if n%2 else "even mirror"
        live = bases
        for count,lam in rounds:
            w,m = folded_weights(n,anti,primes[i-count:i],lam)
            new = [(p,b) for p,b in live if ordered(w,m,anti,p,b)]
            hist[rule,count,lam] += len(live)-len(new)
            live = new
            if (count,lam) == (12,0):
                for p,b in live:
                    first_left[rule, len(p), b] += 1
                if n in (8240,8241,*range(8246,8252)) and live:
                    target_left.append((n,rule,[(len(p),b) for p,b in live]))
            if not live:
                break
        if live:
            final_left.append((n,rule,[(len(p),b) for p,b in live]))
    if (n-lo+1)%1024 == 0:
        print("through", n, "remaining size/rules", len(final_left), flush=True)
print("exclusions by rule, (#primes, projection coefficient)")
for rule in ("even mirror","odd mirror","complement"):
    print(rule, [(stage,hist[(rule,*stage)]) for stage in rounds])
print("survived first active moment alone", sorted(first_left.items()))
print("original targets surviving first moment alone", target_left)
print("remaining size/rules", len(final_left), "first 40", final_left[:40])
```
