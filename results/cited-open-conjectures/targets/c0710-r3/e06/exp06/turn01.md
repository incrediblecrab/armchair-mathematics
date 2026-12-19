```python
from collections import defaultdict, Counter
from itertools import combinations
from math import gcd, isqrt

# Cache positive six-hit parameters by shape.  The height cut here is on
# the *reduced denominator*, not on the numerator or on the root period.
W, QMAX = 56, 3600
params = defaultdict(set)
for q in range(1, QMAX + 1):
    classes = defaultdict(list)
    for x in range(1, q + 1):
        if gcd(x, q) == 1:
            classes[x*x % q].append(x)
    for roots in classes.values():
        k = len(roots)
        for j, x0 in enumerate(roots):
            l = j + 5
            delta = roots[l % k] + (l // k)*q - x0
            x = x0
            while delta*(2*x + delta) <= W*q:
                offsets = []
                z = j + 1
                while True:
                    dx = roots[z % k] + (z // k)*q - x0
                    n, rem = divmod(dx*(2*x + dx), q)
                    assert rem == 0
                    if n > W:
                        break
                    offsets.append(n)
                    z += 1
                for tail in combinations(offsets, 5):
                    params[(0,) + tail].add((x*x, q))
                x += q

# Exact bounded joins.  Normalize on the first hit and count the seventh
# separately, in the open interval between the two six-hit blocks.
byparam = defaultdict(list)
for T, rs in params.items():
    for r, s in rs:
        byparam[r, s].append(T)
joined = mid = 0
best = None
winners = {}
for (r, s), As in byparam.items():
    for d in range(7, W-4):
        Bs = byparam.get((r+d*s, s))
        if not Bs:
            continue
        for A in As:
            if A[-1]+1 >= d:
                continue
            for B in Bs:
                if d+B[-1] > W:
                    continue
                joined += 1
                hits = tuple(i for i in range(W+1)
                             if isqrt(r+i*s)**2 == r+i*s)
                mid += any(A[-1] < i < d for i in hits)
                score = (len(hits), -s, -r)
                if best is None or score > best[0]:
                    best = (score, A, d, B, hits)
                if len(hits) >= 13:
                    winners[r,s] = hits

# Look for a tractable next step beyond the bounded lists: three pairs
# of branch points exchanged by one rational projective involution.
# Its matrix [u,v; w,-u] satisfies w*ab-u*(a+b)-v=0 for each pair.
def matchings(t):
    if not t:
        yield ()
    else:
        for i in range(1, len(t)):
            for M in matchings(t[1:i]+t[i+1:]):
                yield ((t[0], t[i]),) + M

def involutions(T):
    for M in matchings(T):
        (a,b),(c,d),(e,f) = M
        w = (a+b)-(c+d)
        u = a*b-c*d
        v = w*a*b-u*(a+b)
        if w*e*f != u*(e+f)+v or u*u+v*w == 0:
            continue
        g = gcd(gcd(abs(u),abs(v)),abs(w))
        yield (u//g,v//g,w//g)

small = [T for T in params if T[-1] <= 27]
sym = [(T, sorted(params[T]), list(involutions(T))) for T in small]
sym = [row for row in sym if row[2]]
bench = tuple(i for i in range(57) if isqrt(1+24*i)**2 == 1+24*i)
print("benchmark", bench)
print("shape counts: span<=56, <=27, <=27 with involution:",
      len(params),len(small),len(sym))
print("parameter counts:",len(byparam),sum(map(len,params.values())))
print("bounded joins with room for h; with actual h:",joined,mid)
print("best joined progression:",best,"strict wins:",winners)
print("short tractable blocks (shape, reduced parameters, involutions on indices):")
for row in sorted(sym, key=lambda row:(row[0][-1],row[0]))[:35]:
    print(row)
```
