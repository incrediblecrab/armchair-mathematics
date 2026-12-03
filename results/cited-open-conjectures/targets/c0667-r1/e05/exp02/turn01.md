```python
from math import isqrt
from collections import Counter, defaultdict
from functools import lru_cache

# Group all allowed relocations by hub degree b, maximum hub distance D,
# and e=h-b-D. A longest hub path and the other b-1 hub neighbors leave
# exactly e vertices unaccounted for. Relocating j leaves gives e <= j.
S = 1 << 16

@lru_cache(None)
def radius_upper(b, e):
    # All numbers returned are dyadic upper bounds, rounded outwards.
    # After deleting the hub: norm^2 < 2+sqrt(e^2+4), and s <= e+1
    # vertices were distance 2 from the hub (Lemmas 4.3 and 4.4).
    M = 2*S + isqrt((e*e+4)*S*S) + 1
    def sufficient(u):
        z = u*u
        return (z >= max(b*S*S,M*S) and
                (z-b*S*S)*(z-M*S) >= (e+1)*S**4)
    lo, hi = 0, (b+5)*S
    while hi-lo > 1:
        m = (lo+hi)//2
        if sufficient(m):
            hi = m
        else:
            lo = m
    return max(2*S, hi), M

@lru_cache(None)
def pathnum(u, d):
    # S^d p_d(u/S), increasing in both arguments for u/S >= 2.
    if d == 0: return 1
    if d == 1: return u
    return u*pathnum(u,d-1) - S*S*pathnum(u,d-2)

def mass_tests(h,b,e):
    d = h-b-e
    u,M = radius_upper(b,e)
    # From a Perron maximum (squared mass >= 1/h) via the diameter.
    # Any path misses at least b-2 neighbors/subtrees of the hub.
    yield u,1,h,min(h-1,2*d,h-b+1)
    if b*S > M:
        # Alternatively transfer directly from the hub, distance <= d.
        v = (b*S-M)**2
        yield u,v,2*v+2*(e+1)*S*S,d

survive = {c:defaultdict(list) for c in (1,3,5)}
eligible = Counter()
for h in range(15,100):
    n = 2*h+1
    B = max((k-1)**(n-2*k-2) for k in range(3,h))
    # G_n <= 1/sqrt(B). Under g <= 5/sqrt(B), R <= r + 1/1024.
    assert B > (5*1024)**2
    for e in (1,2,3):
        for b in range(1,h-e):
            d = h-b-e
            if (b == 1 and d == 1) or (d == 1 and e):
                continue
            eligible[e] += 1
            thresholds = {1,3,5}
            for u,an,ad,dist in mass_tests(h,b,e):
                # R*g >= 2*p_a^2 >= 2*(an/ad)/p_dist(u/S)^2.
                num = 2*an*S**(2*dist+1)
                den = ad*(u+S//1024)*pathnum(u,dist)**2
                thresholds = {c for c in thresholds
                              if B*num*num <= c*c*den*den}
                if not thresholds: break
            for c in thresholds:
                survive[c][h].append((b,e))
print("group counts before pruning:", sorted(eligible.items()))
for c, byh in survive.items():
    counts = Counter(e for L in byh.values() for _,e in L)
    print("threshold",c,"surviving groups by defect",sorted(counts.items()),
          "orders h", (min(byh),max(byh)) if byh else None)
    if c == 1:
        for h,L in byh.items(): print("h",h,"(hub degree,defect)",L)
    else:
        print("count by h:",[(h,len(L)) for h,L in byh.items()])
```
