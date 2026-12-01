```python
from collections import Counter
from functools import cache
from fractions import Fraction
from math import comb, gcd

@cache
def G(n, k, q):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return G(n-1, k-1, q) + q**k * G(n-1, k, q)

def gamma(r, q, m):
    N = [0]
    for j in range(1, r):
        a = G(r,j,q) - m*G(r-1,j,q) + (m-1)*G(r-2,j,q)
        b = q**(r-j)*G(r-1,j-1,q) - (m-1)*q**(r-1-j)*G(r-2,j-1,q)
        assert a == b
        N.append(a)
    n = 1 << (r-1)
    f = [1] * n
    for mask in range(1, n):
        j = mask.bit_length()
        prev = mask ^ (1 << (j-1))
        i = prev.bit_length()
        f[mask] = f[prev]*G(r-i,j-i,q) if prev else N[j]
    for i in range(r-1):
        bit = 1 << i
        for mask in range(n):
            if mask & bit:
                f[mask] -= f[mask ^ bit]
    assert min(f) >= 0
    g = [0] * ((r-1)//2+1)
    for S in range(n//2):
        if not (S & (S << 1)):
            g[S.bit_count()] += f[(n-1) ^ S]
    return g

def chow(r, g):
    h = [0]*r
    for i, a in enumerate(g):
        for j in range(r-2*i):
            h[i+j] += a*comb(r-1-2*i,j)
    return h

def primitive(a):
    while a and not a[-1]:
        a.pop()
    if not a:
        return []
    d = gcd(*a)
    return [v//d for v in a]

def sturm(a):
    a = primitive(list(a))
    seq = [a]
    b = primitive([i*a[i] for i in range(1,len(a))])
    while b:
        seq.append(b)
        while len(a) >= len(b):
            shift = len(a)-len(b)
            c = a[-1] if b[-1] > 0 else -a[-1]
            a = [v*abs(b[-1]) for v in a]
            for i, v in enumerate(b):
                a[shift+i] -= c*v
            a = primitive(a)
        a, b = b, [-v for v in a]
    return seq

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a,b in zip(signs,signs[1:]))

def certificate(g):
    seq = sturm(g)
    if len(seq[-1]) > 1:
        from sympy import Poly, symbols
        p = Poly.from_list(g[::-1], gens=symbols('t')).sqf_part()
        seq = sturm([int(c) for c in p.all_coeffs()[::-1]])
    return (len(seq[0])-1,
            variations([p[-1]*(-1)**(len(p)-1) for p in seq]),
            variations([p[0] for p in seq]),
            variations([p[-1] for p in seq]))

qs = (3,5,11,31,127)
total = hits = 0
for r in range(5,13):
    counts = Counter()
    for q in qs:
        A, B = gamma(r,q,1), gamma(r,q,q-1)
        assert all((b-a) % (q-2) == 0 for a,b in zip(A,B))
        slope = [(b-a)//(q-2) for a,b in zip(A,B)]
        for m in range(1,q):
            g = [a+(m-1)*s for a,s in zip(A,slope)]
            assert min(g) > 0
            d, vm, v0, vp = certificate(g)
            counts[(len(g)-1,d,vm,v0,vp)] += 1
            total += 1
            if vm-v0 != d:
                hits += 1
                if hits <= 2:
                    h = chow(r,g)
                    print("HIT (r,q,m), Gamma, H ascending, Gamma cert, H cert:",
                          (r,q,m), g, h, (d,vm,v0,vp), certificate(h), flush=True)
        if r == 5:
            print("r=5 q=",q,"gamma1/gamma0 at m=1 and q-1:",
                  Fraction(A[1],A[0]), Fraction(B[1],B[0]))
            if q == 3:
                print("two-slice example: Gamma, H (ascending):",B,chow(r,B))
    print("r=",r,"(degree,sqfree degree,V(-inf),V(0),V(+inf)): counts",
          dict(counts), flush=True)
print("TOTAL",total,"HITS",hits)
```
