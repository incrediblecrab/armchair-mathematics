```python
from collections import Counter
from functools import cache
from fractions import Fraction as F
from itertools import product
from math import isqrt

Q = 10**15

@cache
def w(p):
    return isqrt(Q*Q // p)

def S_upper(n, hist):
    return n*Q - 2*sum(c*w(p) for p,c in hist.items())

def sq_upper(d,e):
    return F(1,d) + F(1,e) - F(2*w(d*e),Q)

# Charge each spoke's squared difference to its tip. A tip of degree
# d <= 4 pays at most 1/d per spoke, since 1/sqrt(hub degree) is in
# [0,1] and 2/sqrt(d) >= 1. At maximum S all rim gaps may be long:
# replacing a unit gap by a long one adds 2(z-x)(z-y) >= 0, z=1/sqrt(2),
# since every rim mark here has degree >= 2.
for r,limit in [(2,F(3,5)),(1,F(7,10))]:
    for s in (1,2):
        d = r+s
        charge = F(s,d) + r*sq_upper(d,2)
        assert charge < limit
        print("tip (rim incidences,spokes), certified charge upper:",
              (r,s), charge, "<", limit)

# TWO HUBS. Each tip has one or both spokes; each hub has at least one.
# Choose one spoke per tip. This gives two tree components (possibly
# a singleton hub). Connecting them costs at most two tip leaves.
# Thus k >= max(2,T-2) for arbitrary placements and gap lengths.
# Subdividing a tree edge preserves its leaves. On a non-tree gap hang
# its interior as one pendant path, preserving the leaf count as well.
# At most two endpoint tips; at most four hub rim incidences, each
# costing <= 1/2. Therefore S <= 3T/5 + 2*(7/10-3/5) + 2.
assert F(3*11,5)+F(11,5) <= 11-2
print("Two hubs: T >= 11 certified by S <= (3T+11)/5 <= T-2.")

worst = None
ncase = 0
for T in range(2,11):
    for A in range(T+1):
        for B in range(T-A+1):
            C = T-A-B  # counts: A-only, B-only, both
            if min(A+C,B+C) == 0:
                continue
            for closed in (False,True):
                for a,b in product((0,2) if closed else (0,1,2), repeat=2):
                    # a,b are the two hubs' numbers of rim incidences.
                    ends = 0 if closed else 2-(a==1)-(b==1)
                    for ea in range(min(A,ends)+1):
                        for eb in range(min(B,ends-ea)+1):
                            ec = ends-ea-eb
                            if ec > C:
                                continue
                            H,J = A+C+a,B+C+b
                            hist = Counter()
                            hist[2*H] += a
                            hist[2*J] += b
                            for cnt,r,hs in [(A-ea,2,(H,)),(ea,1,(H,)),
                                             (B-eb,2,(J,)),(eb,1,(J,)),
                                             (C-ec,2,(H,J)),(ec,1,(H,J))]:
                                d = r+len(hs)
                                hist[2*d] += r*cnt
                                for h in hs:
                                    hist[d*h] += cnt
                            gaps = T+(a>0)+(b>0)-(not closed)
                            n = T+2+gaps
                            assert sum(hist.values()) == 2*gaps+A+B+2*C
                            k = max(2,T-2)
                            u = S_upper(n,hist)
                            slack = k*Q-u
                            assert slack >= 0, (T,A,B,C,a,b,ea,eb,ec,slack)
                            ncase += 1
                            if worst is None or slack < worst[0]:
                                worst = (slack,(T,A,B,C,closed,a,b,ea,eb,ec),
                                         k,n,dict(sorted((+hist).items())))
print("Two hubs, T=2..10: signatures checked",ncase,
      "; tightest (scaled k-S lower bound, signature, k, n, histogram):",worst)

# STAGGERED RIM. Each of h cells has one hub and f tips. Of those tips,
# e have two distinct spokes; the rest have one. The stagger is balanced:
# each hub receives f+e spokes. Each cell's first tip has a spoke to its
# own hub, parallel to a rim GAP, which must legally have length >= 2.
# Choose one spoke per tip, including these h first spokes. Connecting
# h components costs at most 2(h-1) tips. Alternatively, each of the h
# forced long gaps can supply a distinct interior leaf (attach at hub).
# Thus k >= max(h,h*f-2*h+2). The charges above give S/h <= 3*f/5+1.
assert F(3*8,5)+1 <= 8-2
print("Staggered: f >= 8 certified for every h by S/h <= 3f/5+1 <= f-2.")

for f in range(1,8):
    best = None
    for e in range(f+1):
        H = f+e+2
        hist = Counter()
        for p,c in [(2*H,2),(6,2*(f-e)),(8,2*e),(3*H,f-e),(4*H,2*e)]:
            hist[p] += c
        u = S_upper(2*(f+1),hist)  # all-long order and edge counts PER CELL
        k_per_h = max(1,f-2)
        assert u <= k_per_h*Q
        if best is None or u > best[0]:
            best = (u,e,dict(sorted((+hist).items())))
    print("f =",f,"; k/h >=",k_per_h,"; greatest certified S/h upper",
          "(scaled), e, per-cell histogram:",best)
```
