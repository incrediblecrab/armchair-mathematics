```python
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from math import gcd, lcm

@cache
def parts(n, top):
    if n == 0:
        return ((),)
    return tuple((i,) + t for i in range(1, min(n, top) + 1)
                 for t in parts(n-i, i))

@cache
def cent(d, lam):
    b = 2**d
    c = Q(b**sum(sum(i >= j for i in lam)**2 for j in range(1, max(lam)+1)))
    for m in Counter(lam).values():
        for j in range(1, m+1):
            c *= 1 - Q((-1)**(d*j), b**j)
    assert c.denominator == 1
    return c.numerator

# Refine the PSU6(2) eigenline computation by projective element order.
L = lcm(*(2**d-(-1)**d for d in range(1, 7)))
# dimension, determinant, fixed lines, first eigenvalue exponent,
# gcd of exponent differences with L, order of unipotent part.
S = {(0, 0, 0, -1, L, 1): Q(1)}
for d in range(1, 7):
    M = 2**d - (-1)**d
    seen = set()
    for a in range(M):
        if a in seen:
            continue
        orb = []
        x = a
        while x not in seen:
            orb.append(x)
            seen.add(x)
            x = -2*x % M
        if len(orb) != d:
            continue
        det, rem = divmod(3*sum(orb), M)
        assert not rem
        exps = [x*(L//M) for x in orb]
        T = defaultdict(Q, S)
        for k in range(1, 6//d + 1):
            for lam in parts(k, k):
                fixed = 0
                if d == 1:
                    m = lam.count(1)
                    v = 4**(len(lam)-m) * ((4**m + (-2)**m)//2)
                    fixed, rem = divmod(v-1, 3)
                    assert not rem
                u = 1 << (max(lam)-1).bit_length()
                for (n, j, f, base, diff, unip), w in S.items():
                    if n+d*k <= 6:
                        b = exps[0] if base == -1 else base
                        g = gcd(diff, *(x-b for x in exps))
                        T[n+d*k, (j+k*det)%3, f+fixed, b, g, max(unip,u)] += w/cent(d,lam)
        S = T

dist = defaultdict(Q)
for (n, j, f, b, g, u), w in S.items():
    if (n,j) == (6,0):
        dist[f, (L//g)*u] += 3*w
assert sum(dist.values()) == 1
assert sum(f*w for (f,o),w in dist.items()) == 1
assert sum(f*f*w for (f,o),w in dist.items()) == 3
print("PSU6(2): (fixed commuting neighbors, projective order, mass)")
print(sorted((f,o,str(w)) for (f,o),w in dist.items()))

# For H22 = 2.PSU6(2), let X be the total number of Fi22 points fixed.
# X >= 1+f. The central transposition t swaps every noncommuting pair
# {s,tst}; for odd quotient order, one lift has a power equal to t
# and hence X=1+f. If 11 divides the quotient order, BOTH lifts have
# X=1+f: the noncommuting suborbit has size 2816, and its stabilizer
# has no factor 11. Check that last divisibility directly.
H22 = 2*9196830720
assert H22 % 2816 == 0
print("noncommuting point stabilizer order:", H22//2816,
      "factor 11 present:", (H22//2816)%11 == 0)
# If 11 is present in the stabilizer, do NOT use the both-lift inference.
def pinned(o):
    if o%11 == 0 and (H22//2816)%11 != 0:
        return Q(1)
    return Q(o%2, 2)

# Size bias: E_Fi22[f22/(1+f22)] = E_H22[1/(1+X)].
# Rank 3 gives E_H22 X=3. The exact surplus above the line through
# (2,1/3),(3,1/4) is (X-2)(X-3)/(12*(1+X)).
def surplus(x):
    return Q((x-2)*(x-3), 12*(1+x))
lo22 = sum(w*Q(f,1+f) for (f,o),w in dist.items())
lo23 = Q(1,4)
for (f,o),w in dist.items():
    x = 1+f
    lo23 += w * (surplus(x) if x >= 2 else pinned(o)*surplus(1))
print("Fi22 lower bound", lo22, "margin", lo22-Q(89,325))
print("H22 certified mass X=1", sum(w*pinned(o) for (f,o),w in dist.items() if not f))
print("Fi23 lower bound from commuting neighbors", lo23, "margin", lo23-Q(89,325))

# For Fi24' the same size-bias step now needs the law of X23 in
# H23=2.Fi22. Print exact guaranteed Fi22 masses usable in that step.
# A pinned lift of an odd-order quotient has order 2*o, not o.
known = defaultdict(Q)
for (f,o),w in dist.items():
    x = 1+f
    if o%2:
        known[x,2*o] += w/(2*x)
        if pinned(o)==1:
            known[x,o] += w/(2*x)
print("Fi22 certified lower masses (fixed points, order, mass):",
      sorted((x,o,str(w)) for (x,o),w in known.items()))
```
