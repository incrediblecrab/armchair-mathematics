```python
from fractions import Fraction as Z
from itertools import combinations_with_replacement
from functools import lru_cache
from math import isqrt, comb

# A size-independent certificate: randomly order the branch vertices and
# keep those earlier than every other branch vertex within distance two.
# Their closed neighborhoods are disjoint, so their star F values add.
# For a branch vertex of degree d, h pendant threads, direct branch-neighbor
# degrees E, and ell remaining incidences, its inclusion probability is at
# least 1/(1+ell+sum(E)). This applies on every shortest mask, including returns.
# Independently, L-2 >= max(Delta-2,h_total-2) >= (1-2/Delta)*h_total.
# Combine these two bounds with a single rational weight alpha.
S = 1 << 56
@lru_cache(None)
def f_bounds(a,b):
    # f = 1/a+1/b - 2*sqrt(ab)/(ab)
    p = a*b
    z = isqrt(p*S*S)
    w = z + (z*z != p*S*S)
    return (Z((a+b)*S-2*w,p*S), Z((a+b)*S-2*z,p*S))

def solve(D):
    # Intersect the alpha constraints for every possible local signature.
    # hi-Q gives an inner (rigorous sufficient) interval; lo-Q gives an
    # outer interval, used to identify a real obstruction to this method.
    left, right = [Z(0)]*2, [Z(1)]*2
    argleft, argright = [None]*2, [None]*2
    signatures = 0
    for d in range(3,D+1):
        for a in range(d+1):
            for E in combinations_with_replacement(range(3,D+1),a):
                qdir = [sum((f_bounds(d,e)[i]/2 for e in E),Z(0)) for i in (0,1)]
                for h in range(d-a+1):
                    ell = d-a-h
                    sig = (d,h,ell,E)
                    P = Z(d-2,1+ell+sum(E))
                    V = Z((D-2)*h,D)
                    # Direct pendants cost at least as much Q as subdivided ones.
                    for i in (0,1):
                        q = qdir[i] + ell*f_bounds(d,2)[i] + h*f_bounds(d,1)[i]
                        if P == V:
                            if q > V:
                                left[i],argleft[i] = Z(2),sig
                        else:
                            cut = (q-V)/(P-V)
                            if P > V and cut > left[i]:
                                left[i],argleft[i] = cut,sig
                            if P < V and cut < right[i]:
                                right[i],argright[i] = cut,sig
                    signatures += 1
    assert signatures == sum(comb(d+D-1,D-1) for d in range(3,D+1))
    print("Delta",D,"signatures",signatures)
    if left[1] <= right[1]:
        alpha = next(Z(p,q) for q in range(1,10001) for p in range(q+1)
                     if left[1] <= Z(p,q) <= right[1])
        print("  universal leaf certificate, rational packing weight:",alpha,
              "extremal signatures (d,h,ell,E):",argleft[1],argright[1])
        return True
    assert left[0] > right[0]
    print("  incompatible necessary cuts for this local charging scheme:",
          "alpha >=",left[0],"at",argleft[0],"and alpha <=",right[0],"at",argright[0])
    return False

for D in range(3,10):
    if not solve(D):
        break
```
