```python
from fractions import Fraction as F
from math import gcd, isqrt
from sympy import factorint

# Identify independent directions on each surviving fourth-anchor curve.
# The two squareclasses of x and x-A give the full rational 2-descent map.
# At a zero factor its replacement is the product of the other two factors.
def sf(t):
    t = F(t)
    z = t.numerator * t.denominator
    assert z
    out = -1 if z < 0 else 1
    for p,m in factorint(abs(z)).items():
        if m % 2:
            out *= int(p)
    return out

def image(P,A,B):
    if P is None:
        return (1,1)
    x,y = P
    z = [x, x-A, x+B]
    return (sf(z[0] or z[1]*z[2]), sf(z[1] or z[0]*z[2]))

def extend(S,h):
    def mul(i,j):
        g = gcd(i,j)
        return i*j//(g*g)
    return S | {(mul(i,h[0]),mul(j,h[1])) for i,j in S}

def add(P,Q,A,B):
    if P is None: return Q
    if Q is None: return P
    x,y = P
    t,w = Q
    if x == t and y == -w: return None
    l = ((3*x*x+2*(B-A)*x-A*B)/(2*y)) if x == t else (y-w)/(x-t)
    z = l*l-(B-A)-x-t
    return (z,l*(x-z)-y)

def small(A,B,H):
    D = [1]
    for p in factorint(A*B):
        D += [int(p)*k for k in D]
    pos = sorted(k*r*r for k in D for r in range(1,isqrt(H//k)+1))
    out = [(F(0),F(0))]
    for j in range(1,isqrt(H)+1):
        jj = j*j
        for n in pos:
            if gcd(j,n) != 1: continue
            for i in (n,-n):
                w = i*(i-A*jj)*(i+B*jj)
                if w < 0: continue
                y = isqrt(w)
                if y*y == w:
                    out.append((F(i,jj),F(y,j*jj)))
    return sorted(out, key=lambda P:(max(abs(P[0].numerator),P[0].denominator),
                                    P[0].denominator, P[0]))

def fmt(P):
    return None if P is None else tuple(map(str,P))

for A,B,rank,families in [
    (1,2808,1,[(1,53)]),
    (2,2754,2,[(1,52),(2,53)])
]:
    tor = [None,(F(0),F(0)),(F(A),F(0)),(F(-B),F(0))]
    if A == 1:
        T = F(54),F(2862)
        assert add(T,T,A,B) == (F(1),F(0))
        tor += [add(T,P,A,B) for P in tor]
    S = {image(P,A,B) for P in tor}
    print("curve", (A,B), "torsion squareclass image", sorted(S))
    basis = []
    for P in small(A,B,1<<18):
        h = image(P,A,B)
        if h not in S:
            basis.append(P)
            S = extend(S,h)
            print("independent point",fmt(P),"squareclass",h)
        if len(basis) == rank: break
    assert len(basis) == rank
    print("full E(Q)/2E(Q) image size",len(S),
          "; these directions together with torsion have finite odd index")
    # Locate previously known small slopes in the two-dimensional subgroup,
    # for positive controls in a larger Mordell-Weil lattice sieve.
    box = {(0,)*rank:None}
    for j,R in enumerate(basis):
        ext = {}
        for k,P in box.items():
            for sign in (1,-1):
                Q = P
                D = R[0],sign*R[1]
                for n in range(11):
                    key = list(k)
                    key[j] = sign*n
                    ext[tuple(key)] = Q
                    Q = add(Q,D,A,B)
        box = ext
    for d,e in families:
        c = 54*d
        P0 = F(c),F(c*e)
        found = []
        for k,R in box.items():
            P = add(P0,add(R,R,A,B),A,B)
            if P is None or P[0] <= c: continue
            s = (P[0]-c)/(e*c)
            h,b = s.numerator,s.denominator
            if (b+54*h).bit_length() > 128: continue
            hits = []
            for i in range(55):
                w = b*(b+i*h)
                y = isqrt(w)
                if y*y == w: hits.append(i)
            assert {0,d,e,54} <= set(hits)
            found.append((k,str(s),hits))
        print("anchors",(d,e),"box radius 10, normalized endpoint < 2^128:",
              found,flush=True)
```
