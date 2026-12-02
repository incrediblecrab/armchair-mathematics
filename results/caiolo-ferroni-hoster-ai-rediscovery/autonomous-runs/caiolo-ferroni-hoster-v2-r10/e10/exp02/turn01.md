```python
import sympy as S
from functools import cache
from math import comb, factorial, isqrt, prod

q, x = S.symbols("q x")

@cache
def gauss(n, k):
    if not 0 <= k <= n:
        return S.Integer(0)
    if k == 0 or k == n:
        return S.Integer(1)
    return S.expand(gauss(n-1, k-1) + q**k * gauss(n-1, k))

@cache
def choose(n, k):
    if isinstance(n, int):
        return S.Integer(comb(n, k))
    return S.expand(prod(n-i for i in range(k)) / S.Integer(factorial(k)))

# Flags of ranks encoded by mask, in the product of a subspace lattice
# of vector dimension n and a Boolean lattice on j free points.
@cache
def flags(n, j, mask):
    if not mask:
        return S.Integer(1)
    r = mask.bit_length()
    rest = mask ^ (1 << (r-1))
    return S.expand(sum(gauss(n, k)*choose(j, r-k)*flags(k, r-k, rest)
                        for k in range(min(n, r)+1)))

def beta(n, j, mask):
    return S.expand(sum((-1)**((mask ^ u).bit_count()) * flags(n, j, u)
                        for u in range(mask+1) if u & mask == u))

@cache
def W(n, j):
    return S.Matrix([beta(n, j, 7),
                     sum(beta(n, j, u) for u in (6, 5, 3)),
                     beta(n, j, 2)])

# Q = PG(7,q) plus q^4 free points. Blocks are graphs over F_(q^4)
# of z -> a*z + b*z^q + c*z^(q^2) + d*z^(q^3), paired with free point d.
# A flag-h entry indexed by T union {4} equals the sum of beta(T)
# below the coatoms, minus beta(T) on the unchanged lower ranks.
unpacked = sum((gauss(8,k)*choose(q**4,4-k)*W(k,4-k)
                for k in range(5)), S.zeros(3,1)) - W(8,q**4)
delta = (W(4,0) + gauss(4,3)*W(3,1) - W(4,1)).applyfunc(S.expand)
base = (unpacked - q**16*delta).applyfunc(S.expand)
print("W(3,1):", list(W(3,1)))
print("per omission:", [S.factor(p) for p in delta])
print("fully packed (degree, leading coefficient):",
      [(S.degree(p,q), S.LC(S.Poly(p,q))) for p in base])
print("fully packed polynomials:", list(base))

def at(v, m):
    return tuple(int(p) for p in (base + m*delta).subs(q,v))

# Independent definition-level computation. Rows are upper-flat types;
# Z[i,j] counts lower flats of type j inside a fixed flat of type i.
# In this convention convolution becomes reversed matrix multiplication.
def inversion(v, m, z):
    types = [(k,r-k) for r in range(5) for k in range(r+1)] + ["B","E"]
    rank = [sum(t) for t in types[:-2]] + [4,5]
    N = len(types)
    Z = S.eye(N)
    g = lambda n,k: int(gauss(n,k).subs(q,v))
    for i, t in enumerate(types):
        for j, u in enumerate(types[:i]):
            if rank[j] >= rank[i]:
                continue
            if t == "E" and u == "B":
                Z[i,j] = v**16-m
                continue
            n, f = (8,v**4) if t == "E" else (4,1) if t == "B" else t
            k, l = u
            h = g(n,k)*comb(f,l)
            if t == "E":
                if u == (4,0):
                    h -= v**16-m
                if u == (3,1):
                    h -= (v**16-m)*g(4,3)
            assert h >= 0
            Z[i,j] = h
    def twist(y):
        return S.Matrix(N,N,lambda i,j:
                        Z[i,j]*y**(rank[i]-rank[j]) if Z[i,j] else 0)
    K = twist(-1)*twist(-z).inv()  # (chi^rev)^sgn
    B = (K-z*S.eye(N))/(z-1)      # reduced kernel, diagonal -1
    return -B.inv()[-1,0]

for v in (64,256):
    for num, den in ((1,4),(1,1)):
        m = num*isqrt(v**31)//den
        a,b,c = at(v,m)
        D = b*b-4*a*c
        print("q,s,m,D-sign:",v,S.Rational(num,den),m,S.sign(D))
        if v == 256 and den == 4:
            H = S.Poly(a*(1+x)**4+b*x*(1+x)**2+c*x**2,x)
            for z in (0,-1,2,3,4):
                assert inversion(v,m,z) == H.eval(z)
            print("certified (a,b,c):", (a,b,c))
            print("exact discriminant of G:",D)
            print("quartic gcd degree, Sturm real-root count:",
                  S.gcd(H,H.diff()).degree(),H.count_roots(-S.oo,S.oo))
```
