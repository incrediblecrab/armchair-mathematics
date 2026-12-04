```python
from collections import Counter
from sympy import primerange

cases = {(k,c,s) for k in (3,5,7) for s in range(8,70)
         for c in range(1,(69-s)//7+1) if s+7*c >= 57}
assert len(cases) == 291

# Compute x([k]P) independently by addition, including when F(z) is a
# nonsquare: (u,v) denotes (u,v*Y) over F_p(Y), with Y^2=F(z).
def images(z,p):
    f = (z+21)*(z+7)*(z+3) % p
    if not f:
        return (z,z,z)  # odd multiples of a point of order two
    def add(T):
        if T is None:
            return z,1
        u,v = T
        if u == z:
            if (v+1) % p == 0:
                return None
            assert v == 1
            m = (3*z*z+62*z+231)*pow(2*f,-1,p) % p
        else:
            m = (v-1)*pow(u-z,-1,p) % p
        w = (m*m*f-31-u-z) % p
        return w,(m*(z-w)-1) % p
    T = (z,1)
    out = []
    for j in range(2,8):
        T = add(T)
        if j & 1:
            out.append(None if T is None else T[0])
    return tuple(out)

# On good reduction both rational maps extend to P^1. Require p not
# dividing c*s*21, so the right side is nonsingular and infinity is
# not a match. Count a common pole at any finite z as a match.
cover = {}
for p in primerange(5,400):
    if p == 7:
        continue
    L = list(zip(*(images(z,p) for z in range(p))))
    excluded = set()
    for k,c,s in cases:
        if c*s % p == 0:
            continue
        def match(z,y):
            den = (21+s*z) % p
            if y is None:
                return den == 0
            return den != 0 and (y*den-21*c*z) % p == 0
        if not any(match(z,y) for z,y in enumerate(L[(k-3)//2])):
            excluded.add((k,c,s))
    cover[p] = excluded

left = cases.copy()
while left:
    p = max(cover, key=lambda p: len(cover[p] & left))
    new = cover[p] & left
    if not new:
        break
    print("prime",p,"newly excluded by k:",sorted(Counter(k for k,c,s in new).items()))
    left -= new
print("uncovered:",len(left),sorted(left)[:10])
```
