```python
from functools import cache
from fractions import Fraction
from math import comb
import sympy as sp

@cache
def weights(r):
    full = (1 << (r-1)) - 1
    W = [[0]*(full+1) for _ in range((r-1)//2+1)]
    for S in range(1 << (r-2)):
        if S & (S << 1):
            continue
        D = full ^ S
        T = D
        while True:
            W[S.bit_count()][T] += (-1)**((D ^ T).bit_count())
            if not T:
                break
            T = (T-1) & D
    return W

def linear_forms(r, n, G):
    # Column t multiplies A_t; column 0 is the empty flag.
    W = weights(r)
    L = [[row[0]] + [0]*(r-1) for row in W]
    for T in range(1, 1 << (r-1)):
        ranks = [t for t in range(1,r) if T & (1 << (t-1))]
        ext = 1
        for a,b in zip(ranks, ranks[1:]):
            ext *= G(n-a, b-a)
        for row, w in zip(L,W):
            row[ranks[0]] += w[T]*ext
    return L

def gamma(L,A):
    return tuple(sum(a*b for a,b in zip(row,A)) for row in L)

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

q = sp.symbols("q")
Q = sp.Poly(q,q,domain=sp.ZZ)
@cache
def GP(a,b):
    if b<0 or b>a: return 0
    if b==0 or b==a: return 1
    return GP(a-1,b-1)+Q**b*GP(a-1,b)

L = linear_forms(7,7,GP)
print("Rank 7, one deleted s-space: s, Gamma coefficients at q=2, degree of Delta, min coefficient of Delta(q+2), # negative coefficients")
for s in range(7):
    g = gamma(L, [1]+[GP(7,t)-GP(s,t) for t in range(1,7)])
    D = disc(g)
    C = D.shift(2).all_coeffs()
    print(s, tuple(v.eval(2) for v in g), D.degree(), min(C), sum(v<0 for v in map(int,C)))
    if min(C) < 0:
        print("  distinct roots above 2:", D.count_roots(2,sp.oo), "Delta(2):", D.eval(2))

@cache
def Gint(q,a,b):
    if b<0 or b>a: return 0
    if b==0 or b==a: return 1
    return Gint(q,a-1,b-1)+q**b*Gint(q,a-1,b)

def record(best,g,key):
    D = disc(g)
    if min(g)<=0 or D<=0:
        print("Exceptional parameter, gamma, discriminant:",key,g,D)
        if D<0:
            raise SystemExit
    scale = g[1]**2 if len(g)==3 else (g[1]*g[2])**2
    if best is None or D*best[1] < best[0]*scale:
        return (D,scale,key,g)
    return best

best = None
count = 0
qs = (2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,31,32,49,64,81,101)
for v in qs:
    G = lambda a,b: Gint(v,a,b)
    for n in range(6,33):
        L = linear_forms(6,n,G)
        for s in range(n):
            g = gamma(L,[1]+[G(n,t)-G(s,t) for t in range(1,6)])
            best = record(best,g,(v,n,s))
            count += 1
print("Rank 6: cases, minimum Delta/b^2, (q,n,s), gamma:",count,Fraction(best[0],best[1]),best[2],best[3])

best = None
count = 0
for p in sp.primerange(11,252):
    G = lambda a,b: Gint(p,a,b)
    L = linear_forms(7,7,G)
    for k in range(p):
        A = [1]+[sum((-1)**j*comb(k,j)*G(7-j,t) for j in range(8-t)) for t in range(1,7)]
        g = gamma(L,A)
        best = record(best,g,(p,k))
        count += 1
print("Vandermonde: cases, minimum Delta/(bc)^2, (p,k), gamma:",count,Fraction(best[0],best[1]),best[2],best[3])
```
