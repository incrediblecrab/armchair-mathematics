```python
from itertools import combinations
from collections import Counter
from math import gcd, isqrt

def canon(t):
    t = sorted(t)
    g = gcd(*(j-t[0] for j in t))
    u = tuple((j-t[0])//g for j in t)
    return min(u, tuple(u[-1]-j for j in reversed(u)))

def sq(n):
    return n >= 0 and isqrt(n)**2 == n

patterns = {canon((0,*c)) for c in combinations(range(1,19),4)}
# Direct empty lists implied by Q(7)=4 and the four-squares AP theorem,
# without attributing any unpublished rational-point computation to [6].
empty = {p for p in patterns if p[-1] <= 6 or
         any(canon(t)==(0,1,2,3) for t in combinations(p,4))}
print("Directly forced empty five-classes:",len(empty),
      "of which span 18:",sum(p[-1]==18 for p in empty))

# Check precisely which catalogue entries, even of larger span in the
# 52-term range of [6], could transfer a complete point list to a witness.
# For any projectivity onto a normalized target one source point maps to
# 0. The images y,z of two other fixed source points then determine it.
def projective_mates(p,H):
    maps = {}
    for a in p:
        b,c,*rest = (j for j in p if j!=a)
        for y in range(1,H+1):
            for z in range(1,H+1):
                if z==y: continue
                ds = [(b-c)*y*(x-a)-(y-z)*(b-a)*(x-c) for x in p]
                ns = [z*(b-c)*y*(x-a) for x in p]
                if any(d==0 or n%d for n,d in zip(ns,ds)):
                    continue
                u = tuple(n//d for n,d in zip(ns,ds))
                if min(u)!=0 or max(u)>H or gcd(*u)!=1:
                    continue
                assert len(set(u))==5 and u[p.index(b)]==y and u[p.index(c)]==z
                t = canon(u)
                # The five denominator factors must differ by rational
                # squares for this map to preserve square progressions.
                ok = all(sq(d*ds[0]) for d in ds)
                maps[t] = maps.get(t,False) or ok
    assert maps[p]
    return maps

supports = [
    (0,1,10,13,18,20,29,35,37,42,51,54,56),
    (0,1,2,11,18,23,28,31,38,45,54,55,56),
]
for S in supports:
    classes = Counter(p for t in combinations(S,5) if (p:=canon(t))[-1]<=18)
    assert len(S)==13 and len(classes)==2 and classes.keys().isdisjoint(empty)
    print("Support:",S)
    for p,n in sorted(classes.items()):
        M = projective_mates(p,51)
        print("  Class / multiplicity:",p,n,
              "branch-projective mates in 52 terms:",len(M),
              "untwisted list-transfer targets:",sorted(t for t,ok in M.items() if ok))
        print("  Every actual occurrence:",[t for t in combinations(S,5) if canon(t)==p])

# Check both signs of every dilation and every admissible placement for
# the known nonconstant directions of the second support and the
# independently complete nonempty rank-zero-quartet class.
for p,a,q in [((0,1,2,11,18),49,120),((0,3,7,12,18),25,8),
              ((0,1,4,9,16),0,1)]:
    hist = Counter()
    best = None
    for d in range(-56//p[-1]-1,56//p[-1]+1):
        if not d or abs(d)*p[-1]>56: continue
        for b in range(max(0,-d*p[-1]), min(56,56-d*p[-1])+1):
            A,Q = d*d*a-b*d*q,d*q
            hits = [(j,isqrt(A+j*Q)) for j in range(57) if sq(A+j*Q)]
            assert set(b+d*i for i in p) <= {j for j,r in hits}
            hist[len(hits)] += 1
            if best is None or len(hits)>len(best[-1]):
                best=(b,d,A,Q,hits)
    print("Direction / signed-embedding histogram / best:",(p,a,q),sorted(hist.items()),best)
```
