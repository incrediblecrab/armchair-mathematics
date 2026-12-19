```python
from fractions import Fraction
from math import comb, gcd, prod
from collections import Counter
import sympy as sp
from sympy.polys.fields import field

def input11(b):
    h, one = b+1, b**0
    c = [one]
    for j in range(1,5):
        e = b*sum(comb(6,j-i)*c[i] for i in range(j))
        e -= h*sum(c[i]*c[l] for i in range(j) for l in range(j)
                   if i+l in (j,j-1))
        c.append(e/(b+2))
    A = [one*((-1)**j*comb(5,j)) for j in range(6)]
    P = [-h*sum(c[i]*comb(i,j)*(-1)**(i-j) for i in range(j,5))
         for j in range(5)] + [b]
    original = P.copy()
    rev = []
    for j in range(11,0,-1):
        if j%2:
            a = P[-1]/A[-1]
            P = [s-a*t for s,t in zip(P,A)]
            assert not P.pop()
        else:
            a = A[-1]/P[-1]
            A = [A[0]]+[s-a*t for s,t in zip(A[1:],P)]
            assert not A.pop()
        assert a
        rev.append(a)
    assert A == [one] and not P
    return original, rev[::-1]

# Reduce the standalone characteristic-zero input to two short polynomial pairs.
G = 0
for t in (-3,3):
    b = Fraction(t)
    P,w = input11(b)
    G = gcd(G, prod(abs(a.numerator)*a.denominator for a in w+[b,b+1]))
    print("b =",t,"; coefficients of B/X in ascending Y powers:",list(map(str,P)))
print("two-input gcd:",G,sp.factorint(G))

# Certify precisely where the characteristic-three input specializes.
F,T = field("T",sp.GF(3))
_,w = input11(T)
bad = {f.monic() for a in w+[T,T+1] for g in (a.numer,a.denom)
       for f,e in g.factor_list()[1]}
degrees = Counter(int(f.degree()) for f in bad)
print("F3 excluded irreducibles by degree:",sorted(degrees.items()),
      "; radical degree:",sum(d*n for d,n in degrees.items()))
for r in (2,3):
    print("legal b in F_"+str(3**r)+":",
          3**r-sum(d*n for d,n in degrees.items() if r%d==0))

Z = sp.Symbol("Z")
mod = sp.Poly(Z**3+Z**2+Z+2,Z,modulus=3)
assert mod.is_irreducible
def red(a):
    return sp.Poly(a,Z,modulus=3).rem(mod)
def evaluate(g):
    return red(sum(int(c)*Z**i for (i,),c in g.items()))
def spec(a):
    return (evaluate(a.numer)*evaluate(a.denom).invert(mod)).rem(mod)
def digit(f):
    return sum(int(f.nth(i))%3 * 3**i for i in range(3))

v = []
for j,a in enumerate(w):
    s = (-1)**j
    v.extend((red(s),s*spec(a if j%2==0 else (T+1)*a)))
word = v+[-a for a in v]
print("F27 using Z^3+Z^2+Z+2, b=Z; odd half digits:",
      tuple(digit(spec(a)) for a in w),"; h,b,trace coefficient:",
      tuple(digit(spec(a)) for a in (T+1,T,T*(T+1)**5)))
for k in (39,40):
    L,R = [red(0)]*(k+1),[red(0)]*(k+1)
    left,right = [tuple(L)],[tuple(R)]
    for j,a in enumerate(word):
        assert not a.is_zero
        u,f,hist = (L,R,left) if not j%2 else (R,L,right)
        u[0] += a
        for i in range(2,k+1):
            t = R[0]*L[i-2] if i%4 in (2,3) else L[0]*R[i-2]
            u[i] = (t-f[i]).rem(mod)
            if not j%2 and i==2:
                u[1] = u[2]
        hist.append(tuple(u))
    assert all(f.is_zero for f in L+R)
    counts = len(set(left[:-1])),len(set(right[:-1]))
    assert counts == (22,22)
    print("F27 Eq (1) at k =",k,": closed zero edge; distinct left/right =",counts)

# Check the determinant identity extracting an odd input from ANY known
# odd-half-length minimal word, not just ones stored with an explicit h.
A,B,C,D,b,g,Z = sp.symbols("A B C D b g Z")
first = sp.Matrix([[A,B],[C,D]])
tail = sp.Matrix([[D,-B+b*Z],[-C+g*Z,A]])  # Z stands for X^m
assert sp.expand(tail.det()-first.det() - Z*(g*B+b*C-b*g*Z)) == 0
print("Odd-half extraction: det(tail)-det(first) = X^m*(g*B+b*C-b*g*X^m).")
```
