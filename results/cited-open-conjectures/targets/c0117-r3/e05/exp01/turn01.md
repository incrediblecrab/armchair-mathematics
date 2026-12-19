```python
from functools import cache
from fractions import Fraction
from math import comb, factorial
import sympy as sp

v, w, h, z, A, B, C, E = sp.symbols("v w h z A B C E")
# Coefficient recurrence for H, multiplied by h / [t^(h-1)]H_v.
assert sp.expand((v+1)**2 - (v-h+1)**2 - h*(2*v+1) + h*(h-1)) == 0
assert sp.expand((1-z)**2 + (2*v+1)*z - (1+(2*v-1)*z+z**2)) == 0
L = lambda s: 1 + (2*s-1)*z + z**2
# A=B_(v-1), B=B_v, C=B_(w-1), E=B_w; no relations among these assumed.
left = B*(L(w)*E-w**2*z**2*C) - (L(v)*B-v**2*z**2*A)*E
right = v**2*z**2*(A*E-B*C) + (w-v)*z*B*(2*E-(w+v)*z*C)
print("symbolic T recurrence residual:", sp.expand(left-right))
assert sp.expand(left-right) == 0

a, t = sp.symbols("a t")
W = 2*a+2+t
margin = sp.expand(W*(W-2*a+1)**2 - a*(W-2*a+2)**2)
print("cleared hook-bound margin at w=2a+2+t:", margin)
assert all(c > 0 for c in sp.Poly(margin, a, t).coeffs())

@cache
def parts(s, cap):
    if s == 0:
        return ((),)
    return tuple((i,)+p for i in range(1, min(s, cap)+1)
                 for p in parts(s-i, i))

@cache
def dim(p):
    # Young branching, independent of both the hook-ratio formula and B.
    if not p:
        return 1
    return sum(dim(p[:i] + ((x-1,) if x > 1 else ()) + p[i+1:])
               for i, x in enumerate(p) if i+1 == len(p) or x > p[i+1])

@cache
def R(k, p):
    b = sum(p)
    return Fraction(dim((k,)+p), comb(k+b, b)*dim(p))

edges = 0
least = None
for b in range(1, 13):
    for s in range(2*b+2, 61):
        k = s-b
        for mu in parts(b, b):
            for i, j in enumerate(mu):
                if i+1 < len(mu) and mu[i+1] == j:
                    continue
                nu = mu[:i] + ((j-1,) if j > 1 else ()) + mu[i+1:]
                old_height = sum(x >= j for x in nu)
                u = k-j+1+old_height
                ratio = R(k, mu)/R(k, nu)
                assert ratio == Fraction(u, u+1)
                assert ratio >= Fraction(k-b+1, k-b+2)
                least = ratio if least is None else min(least, ratio)
                edges += 1
print("exact predecessor-edge checks:", edges, "minimum R ratio:", least)

@cache
def G(s, b):
    assert s >= 2*b >= 0
    return 1 if b == 0 else sum(dim((s-b,)+p)**2 for p in parts(b, b))

@cache
def D(V, W, r):
    assert W > V >= 2*r >= 0
    return sum(G(V,i)*G(W+1,r-i) - G(V+1,i)*G(W,r-i)
               for i in range(r+1))

@cache
def bracket(V, W, b):
    return 2*G(W,b) - ((V+W)*G(W-1,b-1) if b else 0)

def check(V, W, r):
    value = D(V, W, r)
    if r == 0:
        assert value == 0
        return value
    bs = [bracket(V,W,b) for b in range(r)]
    assert min(bs) > 0
    forcing = (W-V)*sum(G(V,i)*bs[r-1-i] for i in range(r))
    recursive = V**2*D(V-1,W-1,r-2) if r >= 2 else 0
    assert value == recursive+forcing and value > 0
    if r == 1:
        assert value == 2*(W-V)
    return value

zeros = positives = 0
for W in range(2, 61):
    for V in range(1, W):
        for r in range(min(12, V//2)+1):
            value = check(V,W,r)
            zeros += value == 0
            positives += value > 0
print("RSK full ordered convolutions, w<=60, r<=12:", zeros, "zeros,", positives, "positives")
V, W, r = 34, 201, 17
print("stable-boundary anchor (m,n,d,D):", V+1, W, V+1+W-r, check(V,W,r))
```
