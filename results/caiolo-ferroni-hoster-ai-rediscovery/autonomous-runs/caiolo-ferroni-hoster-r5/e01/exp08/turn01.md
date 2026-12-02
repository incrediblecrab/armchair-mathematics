```python
from math import prod, comb
from fractions import Fraction
from collections import Counter
import sympy as sp

# W[j,T] is the coefficient of f(T) in gamma_j, by Theorem 4.9.
W = [[0]*32 for _ in range(3)]
for S in range(16):
    if S & (S << 1):
        continue
    U = 31 ^ S
    for T in range(32):
        if T & ~U == 0:
            W[S.bit_count()][T] += (-1)**(U.bit_count()-T.bit_count())

def linear(p, a, b):  # multiply by a + bY
    return [a*u+b*v for u,v in zip(p+[0], [0]+p)]

def convolution(p, r):
    h = [0]*(len(p)+len(r)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(r):
            h[i+j] += a*b
    return h

def slice_polys(q, c):
    C, B = q**c, q**max(6,c)
    # Y=N-B; K clears all Gaussian denominators and powers of C.
    Q = q**10 * prod(q**i-1 for i in range(1,6))
    K = Q*C**5
    g = [[K*row[0]]+[0]*5 for row in W]
    for T in range(1,32):
        ranks = [i+1 for i in range(5) if T >> i & 1]
        a, k = ranks[0], ranks[-1]
        gaps = [v-u for u,v in zip([0]+ranks, ranks)]
        den = q**comb(k,2)*prod(q**i-1 for d in gaps for i in range(1,d+1))
        assert Q % den == 0
        A = [1]
        E = [1]
        for j in range(a):
            A = linear(A, B-q**j, 1)
            E = linear(E, B-C*q**j, 1)
        p = [C**a*h-e for h,e in zip(A,E)]
        for j in range(a,k):
            p = linear(p, B-q**j, 1)
        scale = (Q//den)*C**(5-a)
        for h,row in zip(g,W):
            for i,v in enumerate(p):
                h[i] += row[T]*scale*v
    D = [u-4*v for u,v in zip(convolution(g[1],g[1]), convolution(g[0],g[2]))]
    return B,K,g,D

def at(p,y):
    v = 0
    for a in reversed(p):
        v = v*y+a
    return v

def direct(q,n,s):
    def gaussian(m,k):
        if k>m:
            return 0
        return prod(q**m-q**i for i in range(k))//prod(q**k-q**i for i in range(k))
    f = [1]
    for T in range(1,32):
        r = [i+1 for i in range(5) if T >> i & 1]
        f.append((gaussian(n,r[0])-gaussian(s,r[0]))*
                 prod(gaussian(n-u,v-u) for u,v in zip(r,r[1:])))
    return tuple(sum(a*b for a,b in zip(row,f)) for row in W)

qs = [2,3,4,5,7,8,9,11,13,16,19,23,25,27,32,49,64,81,97,125,256,1024]
cs = list(range(1,21))+[24,32,64]
counts = Counter()
exceptions = []
closest = None
for q in qs:
    for c in cs:
        B,K,g,D = slice_polys(q,c)
        if D[0]>0 and min(D)>=0:
            counts["positive on entire admissible real half-line"] += 1
        else:
            exceptions.append((q,c))
        for n in {max(6,c),max(6,c)+1,max(6,c)+10}:
            y=q**n-B
            vals=[at(p,y) for p in g]
            assert all(v%K==0 for v in vals)
            h=tuple(v//K for v in vals)
            if q<=5 and c<=6:
                assert h==direct(q,n,n-c)
            disc=h[1]**2-4*h[0]*h[2]
            assert at(D,y)==K*K*disc
            if disc<0:
                print("COUNTEREXAMPLE (q,n,s), gamma, D:", (q,n,n-c),h,disc)
                raise SystemExit
            ratio=Fraction(disc,h[1]**2)
            if closest is None or ratio<closest[0]:
                closest=(ratio,(q,n,n-c))
            if q==2 and n==6 and c in (1,3,6):
                print("example (q,n,s), gamma, D:",(q,n,n-c),h,disc)
print("slice counts:",dict(counts), "exceptions:",len(exceptions),exceptions[:20])
print("smallest sampled D/g1^2:",closest)
for q,c in exceptions[:6]:
    B,K,g,D=slice_polys(q,c)
    Y=sp.Symbol("Y")
    P=sp.Poly.from_list(D[::-1],Y)
    print("q,c,B and isolating intervals for roots in Y>=0:",q,c,B,
          P.intervals(inf=0,eps=sp.Rational(1,4)))
```
