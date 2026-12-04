```python
from fractions import Fraction as F
from math import gcd, isqrt, lcm, prod
from collections import Counter
from itertools import combinations
from functools import cache
from sympy import factorint

# Exhaust the old-infinity channel over ALL primitive source sextuples
# of span <=56, without assuming that any finite source list is complete.
# Anchor the first and last required target hits at offsets 0,k. Their
# terms cannot be zero: at old infinity, Z+t_s = D/(c+s) != 0.
def sq(n):
    return n >= 0 and isqrt(n)**2 == n

@cache
def sf(n):
    return prod(int(p) for p,e in factorint(n).items() if e%2)

primitive = [(u,v) for v in range(2,57) for u in range(1,v) if gcd(u,v)==1]
by_k = {}
triples = 0
for k in range(2,57):
    candidates = set()
    for i in range(1,k):
        for u,v in primitive:
            # u/v is the relative reciprocal-index displacement
            # (1/R - 1/(R+i))/(1/R - 1/(R+k)), where R>0.
            B = k*u-i*v
            if B <= 0:
                continue
            A = k*i*(v-u)
            if not (sq(A*(A+B*i)) and sq(A*(A+B*k))):
                continue
            triples += 1
            g = gcd(A,B)
            candidates.add((A//g,B//g))
    by_k[k] = candidates

max_support = 0
max_example = None
six = set()
max_hist = Counter()
for k,candidates in by_k.items():
    for A,B in candidates:
        # A square scale on A+B*j is fixed by the required hit at 0.
        d = sf(A)
        hits = [j for j in range(k+1) if sq(d*(A+B*j))]
        assert hits[0]==0 and hits[-1]==k
        fractions = {j:F(j*(A+B*k),k*(A+B*j)) for j in hits}
        denoms = {v.denominator for v in fractions.values()} - {1}
        spans = {w for b in denoms for w in range(b,57,b)}
        local_best = 0
        for w in sorted(spans):
            J = tuple(j for j in hits if w%fractions[j].denominator==0)
            local_best = max(local_best,len(J))
            if len(J)>max_support:
                max_support = len(J)
                max_example = (A,B,d,k,J,tuple(int(w*fractions[j]) for j in J))
            for inside in combinations(J[1:-1],4):
                T = (0,*inside,k)
                span = lcm(*(fractions[j].denominator for j in T))
                if w != span:
                    continue
                S = tuple(int(w*fractions[j]) for j in T)
                assert gcd(*S)==1 and S[0]==0 and S[-1]<=56
                six.add((A,B,T,S))
        max_hist[local_best] += 1

bench = tuple(i for i in range(57) if sq(1+24*i))
scores = Counter()
best = None
for A,B,T,S in six:
    d = sf(A)
    for n in range(57-T[-1]):
        a,q = d*(A-B*n),d*B
        H = tuple(j for j in range(57) if sq(a+q*j))
        assert set(n+t for t in T)<=set(H)
        scores[len(H)] += 1
        if best is None or (len(H),a,q)>best[:3]:
            best=(len(H),a,q,H,n,T,S)
print("benchmark",len(bench),bench)
print("anchored qualifying triples",triples,
      "distinct (R,k)",sum(map(len,by_k.values())))
print("maximum simultaneous compatible hits per (R,k)",dict(sorted(max_hist.items())))
print("overall max",max_support,"witness (A,B,d,k,target,source)",max_example)
print("anchored six-hit records",len(six),"length-57 placement scores",dict(sorted(scores.items())))
print("best (score,a,q,hits,n,target offsets,primitive source)",best)
```
