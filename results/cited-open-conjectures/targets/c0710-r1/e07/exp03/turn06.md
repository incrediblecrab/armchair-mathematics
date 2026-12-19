```python
from math import gcd, isqrt
from collections import defaultdict, Counter
from functools import lru_cache
from hashlib import sha256
from sympy import factorint

P = (2, 3, 5, 7, 11, 13)
W = 1771561
groups = defaultdict(list)
support = {}

def gen(k, x, mask):
    if k == len(P):
        groups[mask].append(x)
        support[x] = mask
        return
    gen(k+1, x, mask)
    while x <= W//P[k]:
        x *= P[k]
        gen(k+1, x, mask | (1 << k))

gen(0, 1, 0)
sol = {(1,1,2)}
order = sorted(groups, key=lambda m: (m.bit_count(), m))
for h,m in enumerate(order):
    for n in order[h+1:]:
        if m & n or (63 ^ (m|n)).bit_count() < n.bit_count():
            continue
        for x in groups[m]:
            for y in groups[n]:
                for z in (x+y,abs(x-y)):
                    k = support.get(z)
                    if k is not None and not (k & (m|n)):
                        sol.add(tuple(sorted((x,y,z))))
assert sha256("".join(f"{a},{b},{c}\n" for a,b,c in sorted(sol)).encode()).hexdigest() == \
       "283f38951f766cc380b042d884fe6eae2eab95b5df314a88d18bedbdac092d06"

def sq(n):
    return n >= 0 and isqrt(n)**2 == n

@lru_cache(None)
def squarepart(n):
    t = 1
    for p,e in factorint(n).items():
        t *= int(p)**(2*(e//2))
    return t

# Classify ties as well as wins. Pairing gaps up to the benchmark count
# requires K<=11 at 57 as well as at 70, using the same S-unit list.
for N in (57,70):
    tie = sum(sq(1+24*j) for j in range(N))
    klim = (N-1)//((tie-1)//2)
    assert klim == 11
    classes = defaultdict(Counter)
    multiplicities = Counter()
    for v,t,w in sorted(sol):
        for u in {v,t}:
            for K in range(2,klim+1):
                for i in range(1,K):
                    p,d = i*w*w-K*u*u, 2*(K*u-i*w)
                    if p*d <= 0:
                        continue
                    g = gcd(p,d) * (1 if d > 0 else -1)
                    p,d = p//g,d//g
                    A,B = (i*p)**2, i*d*u*(2*p+u*d)
                    lo = K-N+1
                    hits = [j for j in range(lo,N) if sq(A+j*B)]
                    starts = set()
                    for left,right in zip(hits,hits[tie-1:]):
                        starts.update(range(max(lo,right-N+1),min(0,left)+1))
                    if not starts:
                        continue
                    f = squarepart(gcd(A,B))
                    for s in starts:
                        count = sum(s <= j < s+N for j in hits)
                        a,q = (A+s*B)//f, B//f
                        assert f*(a*q**0) == A+s*B and f*q == B
                        classes[count][(a,q)] += 1
                        multiplicities[count] += 1
    print("N",N,"benchmark",tie,"K limit for ties",klim,
          "anchored matches by hit count",sorted(multiplicities.items()))
    for count,cases in sorted(classes.items()):
        by_q = defaultdict(list)
        for a,q in sorted(cases):
            assert sum(sq(a+j*q) for j in range(N)) == count
            by_q[q].append(a)
        for q,starts in sorted(by_q.items()):
            print("  exact hits",count,"square-scale-normalized q",q,
                  "all initial terms",starts)
```
