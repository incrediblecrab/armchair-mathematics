```python
from itertools import combinations as C, combinations_with_replacement as CR
from functools import lru_cache
from collections import Counter
from math import comb, factorial
import sympy as sp

# Check the persistent unequal-height near miss and the adjacent big equality.
# Points are the three binary digits of 0,...,7, realized as (1,p) over F_2.
def mask(points):
    return sum(1 << p for p in points)

top = 255
points = [1 << p for p in range(8)]
lines = [mask(e) for e in C(range(8), 2)]
planes = [mask((i,j,k,l)) for i,j,k,l in C(range(8),4) if i^j^k^l == 0]
proper = points + lines + planes
flats = [0, *proper, top]
sub = lambda A,B: (A & B) == A
e, f, H = mask((1,2)), mask((3,4)), mask(range(4))
assert all(not sub(e|f,G) for G in planes)

# Three generator heights: Y_e, Y_f, alpha; D=h Y_e + j Y_f + (2-j)alpha.
def heights(S):
    return (int(sub(e,S)), int(sub(f,S)), int(S == top))

# Verify integral unit-mass witnesses componentwise, hence for every h>=2.
intervals = 0
for U in flats:
    for G in flats:
        if U == G or not sub(U,G):
            continue
        intervals += 1
        for i,T in enumerate((e,f,top)):
            amount = heights(G)[i] - heights(U)[i]
            available = T & G & ~U
            point = (available & -available) if amount else 0
            assert not amount or point
            assert int(bool(point & (G & ~U))) == amount
            for S in flats:
                if sub(U,S) and sub(S,G):
                    assert int(bool(point & (S & ~U))) >= heights(S)[i]-heights(U)[i]

# Compute cubic intersections directly in presentation (1.1).
@lru_cache(None)
def deg(m):
    support = sorted(set(m), key=int.bit_count)
    if any(not sub(A,B) for A,B in zip(support,support[1:])):
        return 0
    if len(support) == 3:
        return 1
    F = next(T for T in support if m.count(T)>1)
    i = support.index(F)
    U = support[i-1] if i else 0
    G = support[i+1] if i+1<len(support) else top
    p = (F & ~U) & -(F & ~U)
    q = (G & ~F) & -(G & ~F)
    tail = list(m); tail.remove(F)
    return -sum((int(bool(T&p))-int(bool(T&q)))*deg(tuple(sorted([*tail,T])))
                for T in proper if T not in support and bool(T&p)!=bool(T&q))

h = sp.symbols("h", integer=True, positive=True)
def chow(j):
    coeff = {T:(h+2)*int(bool(T&1))-h*int(sub(e,T))-j*int(sub(f,T))
             for T in proper}
    out = 0
    for m in CR([T for T in proper if coeff[T]!=0],3):
        d = deg(tuple(sorted(m)))
        if d:
            n = 6
            for u in Counter(m).values(): n //= factorial(u)
            out += n*d*sp.prod(coeff[T] for T in m)
    return sp.expand(out)

# Independent K check via (1.3). The two pencils through the skew center
# lines are basepoint-free on W. For Z_i=1-[L_{Y_i}^{-1}], Koszul gives
# Z_i^2=0. A product of distinct Z_i is the structure sheaf of the
# intersection of general pencil members (take them over algebraic closure).
# For 0,1,2 members this is W, a blown-up plane, or a strict-transform
# line, respectively. Pullback of O(-k) therefore has the P^(3-i) Euler
# characteristic on the corresponding intersection.
def Kscore(j):
    k = 2-j
    return sp.expand(-sum((-h)**u*(-j)**v*comb(3-u-v-k,3-u-v)
                          for u in (0,1) for v in (0,1)))

print("flats, strict intervals certified:",len(flats),intervals)
for j in (2,1):
    assert [heights(H)[i] for i in range(3)] == [1,0,0]
    V, P = chow(j), Kscore(j)
    assert (V,P) == ((0,1-h) if j==2 else (9*h+4,0))
    print("j =",j,"a = h+2, tallest plane H at height h, h >= 2:",
          "Chow V =",V,"independent K score P =",P)
```
