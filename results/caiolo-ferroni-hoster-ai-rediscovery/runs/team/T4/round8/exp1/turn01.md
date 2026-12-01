```python
from functools import cache
from math import comb, factorial
from collections import Counter
import sympy as sp

q = 25
core = (0, 7, 1)  # radical dimension, nonsingular dimension, determinant square class

def dim(T):
    return T[0] + T[1]

def lines(d):
    return (q**d - 1) // (q - 1)

@cache
def hyperplanes(T):
    r, d, e = T
    out = Counter()
    if r:
        out[r-1, d, e] += lines(r) * q**d
    if d:
        iso = lines(d)
        for c in (-1, 1):
            # -1 is square in F_25. Count normal lines of norm square class c.
            b = (q**(d-1) + e*c*q**((d-1)//2) if d % 2
                 else q**(d-1) - e*q**((d-2)//2))
            assert b % 2 == 0
            if b:
                out[r, d-1, e*c] += b//2
            iso -= b//2
        if iso:
            assert d >= 2 and iso > 0
            out[r+1, d-2, e] += iso
    assert sum(out.values()) == lines(dim(T))
    return out

@cache
def subspaces(T):
    m = dim(T)
    out = Counter({T: 1})
    tmp = Counter()
    for H, b in hyperplanes(T).items():
        for U, a in subspaces(H).items():
            tmp[U] += b*a
    for U, a in tmp.items():
        h = lines(m-dim(U))
        assert a % h == 0
        out[U] = a//h
    for j in range(m+1):
        gauss = sp.prod(q**(m-i)-1 for i in range(j)) // sp.prod(q**(j-i)-1 for i in range(j))
        assert sum(a for U,a in out.items() if dim(U)==j) == gauss
    return out

def spanned(T):
    r, d, e = T
    return d == 0 or d >= 3 or (d == 2 and e == 1)

@cache
def flags(T, b, mask):
    if not mask:
        return 1
    j = mask.bit_length()
    rest = mask ^ (1 << (j-1))
    return sum(a*comb(b, j-dim(U))*flags(U, j-dim(U), rest)
               for U,a in subspaces(T).items()
               if spanned(U) and 0 <= j-dim(U) <= b)

def gamma(f):
    h = list(f)
    for i in range(6):
        for m in range(64):
            if m & (1 << i):
                h[m] -= h[m ^ (1 << i)]
    return tuple(sum(h[63 ^ s] for s in range(32)
                     if not (s & (s << 1)) and s.bit_count() == j)
                 for j in range(4))

def loss(m):
    if not m & 32:
        return 0
    ranks = [j for j in range(1,6) if m & (1 << (j-1))]
    a, size = 1, 7
    for j in reversed(ranks):
        a *= comb(size,j)
        size = j
    return a*(6-max(ranks,default=0))

a = gamma([loss(m) for m in range(64)])
assert a == (1,114,720,272)
print("gamma loss per tightening:", a)

@cache
def G(n):
    return gamma([flags(core,n,m) for m in range(64)])

rows = [G(n) for n in range(7)]
C = []
while rows:
    C.append(rows[0])
    rows = [tuple(y-x for x,y in zip(L,R)) for L,R in zip(rows,rows[1:])]
print("binomial coefficients of G(n), rows j=0..6:")
for row in C:
    print(row)
for n in (7,9,14,25):
    assert G(n) == tuple(sum(comb(n,j)*C[j][i] for j in range(7)) for i in range(4))

v,z = sp.symbols("v z")
def P(x):
    return sp.Poly(x, v,z,domain=sp.QQ)
def B(shift,j):
    return P(sp.prod(v+shift-i for i in range(j))/factorial(j))
g = [sum((C[j][i]*B(9,j) for j in range(7)), P(0)) for i in range(4)]
def disc(p):
    d,c,b,a = p
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

# n=9+v, k=z*K/(1+z). Homogeneity clears (1+z)^4 exactly.
for label,K in (("7 does not divide n", B(8,6)/7),
                ("7 divides n", (B(8,6)+6)/7),
                ("packing upper bound", B(9,6)/7)):
    K = P(K)
    end = [gi-ai*K for gi,ai in zip(g,a)]
    lifted = [gi + P(z)*ei for gi,ei in zip(g,end)]
    D = disc(lifted)
    print(label)
    print("minimum endpoint gamma coefficients:", [min(p.coeffs()) for p in end])
    for h in range(5):
        row = [D.nth(i,h) for i in range(25)]
        print("z-degree",h,"positive/zero/negative counts",
              tuple(sum(1 for c in row if sp.sign(c)==s) for s in (1,0,-1)),
              "min coefficient",min(row))
```
