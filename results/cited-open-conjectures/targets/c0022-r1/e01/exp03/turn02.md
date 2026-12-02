```python
from math import comb
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
import sympy as sp

def C(n, t):
    return comb(n, t) if 0 <= t <= n else 0

def common(r, delta, s, h):
    # For two r-sets at exchange distance h, choose t elements from
    # each exclusive part, r-s-t from the intersection, s-t from neither.
    return sum(C(h,t)**2 * C(r-h,r-s-t) * C(r+delta-h,s-t)
               for t in range(min(h,r-s,s)+1))

counts = Counter()
exceptions = []
for r in range(1, 33):
    for delta in range(49):
        for s in range(1, r+1):
            a = r-s
            b = a+delta
            H = min(r, 2*s, a+b)
            p = [common(r,delta,s,h) for h in range(r+1)]
            assert all((p[h] > 0) == (h <= H) for h in range(r+1))
            if H == r:
                counts["all same-sheet vertices within two steps"] += 1
            elif H == 0:
                counts["no moves in two steps"] += 1
            elif H == 1:
                assert a == 0 and delta == 1
                counts["doubled Odd"] += 1
            else:
                if H == 2*s:
                    assert p[H] == C(2*s,s)**2
                    assert p[1]*s == (2*a+delta)*C(r-1,s-1)*C(r+delta-1,s-1)
                    # Minimum p[1] for fixed s occurs at r=2s+1, delta=0.
                    bound = Q(2*s,s+1)
                else:
                    assert H == a+b and p[H] == C(H,a)**2
                    assert p[1] == (C(r-1,a)*C(r+delta-1,b-1)
                                    + C(r-1,a-1)*C(r+delta-1,b))
                    # Minimum p[1] for fixed a,b occurs at r=H+1.
                    bound = Q(H*C(2*b,b),(b+1)*C(H,a))
                assert Q(p[1],p[H]) >= bound >= 1
                if p[1] == p[H]:
                    exceptions.append((2*r+delta,r,s))
                else:
                    counts["different inward counts already at distance two"] += 1
print("Two-step classification, 1<=r<=32 and 0<=n-2r<=48:", dict(counts))
print("Exceptional equalities with 2<=H<r:", exceptions)

for n,r,s in exceptions:
    sets = list(map(frozenset, combinations(range(n),r)))
    seen = {(0,sets[0])}
    frontier = seen.copy()
    sizes = []
    while frontier:
        sizes.append(len(frontier))
        frontier = {(1-e,Y) for e,X in frontier for Y in sets if len(X-Y)==s} - seen
        seen.update(frontier)
    assert len(seen) == 2*len(sets)
    print("Explicit BFS", (n,r,s), "layer sizes:", sizes, "diameter:", len(sizes)-1)

r,t,d,i = sp.symbols("r t d i", positive=True, integer=True)
alpha = (2*r+1)/(r*(r+1))
even = lambda t: 1-alpha*t
odd = lambda t: r/(r+1)-alpha*t
# Recurrence (7) for theta_1=r, with c_{2t}=t, c_{2t+1}=t+1.
assert sp.simplify(r*even(t)-t*odd(t-1)-(r+1-t)*odd(t)) == 0
assert sp.simplify(r*odd(t)-(t+1)*even(t)-(r-t)*even(t+1)) == 0
Fe = lambda i: (d-1)*i/d
Fo = lambda i: (d-1)*i**2/(d*i-1)
assert sp.simplify((2*t)**2*(1-odd(0))/(1-even(t))-Fe(2*t).subs(d,2*r+1)) == 0
assert sp.simplify((2*t+1)**2*(1-odd(0))/(1-odd(t))-Fo(2*t+1).subs(d,2*r+1)) == 0
print("Doubled Odd scores (d=2r+1): even", Fe(i), "odd", Fo(i))
print("Cleared consecutive gaps, divided by d-1, even->odd and odd->even:",
      sp.cancel((Fo(i+1)-Fe(i))*d*(d*(i+1)-1)/(d-1)),
      sp.cancel((Fe(i+1)-Fo(i))*d*(d*i-1)/(d-1)))
print("Endpoint score:", sp.factor(Fo(d)))
```
