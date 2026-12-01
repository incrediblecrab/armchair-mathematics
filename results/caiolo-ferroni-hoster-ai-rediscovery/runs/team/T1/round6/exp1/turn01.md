```python
from functools import cache
from math import comb
from fractions import Fraction
import sympy as sp

# A proper lower interval is B_u times v copies of L(U_{2,3}).
# A two-point line contributes two Boolean coordinates.
@cache
def flats(u, v):
    counts = {}
    for a in range(u + 1):
        for c in range(v + 1):
            for b in range(v - c + 1):
                key = (a + b, c)
                counts[key] = counts.get(key, 0) + (
                    comb(u, a) * comb(v, c) * comb(v-c, b) * 3**b
                )
    return tuple((i, j, n) for (i, j), n in counts.items())

def accumulate(out, p, length, weight):
    for i, a in enumerate(p):
        for h in range(length):
            out[i+h] += weight*a

@cache
def F(u, v):
    n = u + 2*v
    if not n:
        return (1,)
    out = [0]*(n+1)
    for i, j, mult in flats(u, v):
        d = n-i-2*j
        if d:
            accumulate(out, F(i,j), d+1, (-1)**(d+1)*mult)
    assert out == out[::-1]
    return tuple(out)

def H(k, r, j):
    out = [0]*r
    for a, b, mult in flats(2*(k-j), j):
        d = r-a-2*b
        if d > 0:
            # Combine the top term of Prop. 4.7 with Prop. 4.6.
            accumulate(out, F(a,b), d, (-1)**(d+1)*mult)
    assert out == out[::-1]
    return out

def gamma(h):
    n = len(h)-1
    rem = list(h)
    g = []
    for i in range(n//2+1):
        a = rem[i]
        g.append(a)
        for t in range(n-2*i+1):
            rem[i+t] -= a*comb(n-2*i,t)
    assert not any(rem)
    return g

@cache
def euler(n):
    if n <= 1:
        return (1,)
    p = euler(n-1)
    return tuple((i+1)*(p[i] if i<len(p) else 0)
                 + (n-i)*(p[i-1] if i else 0) for i in range(n))

def uniform(n,r):
    h = [comb(n-1,r-1)] + [0]*(r-1)
    for j in range(r-1):
        w = comb(n,j)*comb(n-j-1,r-j-1)
        for i,a in enumerate(euler(j)):
            for s in range(1,r-j):
                h[i+s] += w*a
    return h

def rows(k,r):
    hh = [H(k,r,j) for j in range(k+1)]
    assert hh[0] == uniform(2*k,r)
    pp = list(map(gamma,hh))
    cc = [[sum((-1)**(j-i)*comb(j,i)*pp[i][s] for i in range(j+1))
           for s in range(len(pp[0]))] for j in range(k+1)]
    assert all(c[0] == comb(2*k-j-1,r-j-1) for j,c in enumerate(cc))
    return cc

def signed_value(c,t):
    # denominator-cleared C(-t)
    a,b = t.numerator,t.denominator
    return sum(v*(-a)**i*b**(len(c)-1-i) for i,v in enumerate(c))

y = sp.Symbol('y')
def poly(c,flip=False):
    return sp.Poly.from_list([a*((-1)**i if flip else 1)
                              for i,a in reversed(list(enumerate(c)))], y)

def witness(k,r,j,C):
    for tpow in range(256):
        t = 2**tpow
        g = [sum(comb(j,i)*t**i*C[i][s] for i in range(j+1))
             for s in range(len(C[0]))]
        gp = poly(g)
        if gp.count_roots(-sp.oo,0) == gp.degree() and gp.gcd(gp.diff()).degree()==0:
            continue
        h = [0]*r
        for i,a in enumerate(g):
            for s in range(r-2*i):
                h[i+s] += a*comb(r-1-2*i,s)
        hp = poly(h)
        sq = hp.sqf_part()
        st = sq.sturm()
        def var(sign):
            signs = [sp.sign(p.LC())*(sign**p.degree()) for p in st]
            return sum(a!=b for a,b in zip(signs,signs[1:]))
        if var(-1)-var(1) < sq.degree() or sq.count_roots(0,sp.oo)>0:
            print("WITNESS",k,r,[2+t]*j+[2]*(k-j),"H ascending",h,
                  "squarefree degree and variations at infinities",sq.degree(),var(-1),var(1))
            return
    print("No finite witness through t=2^255")

def cut(L,R):
    dyad = [Fraction(2)**q for q in range(-80,31)]
    candidates = [s for s in dyad if L<s<R]
    if not candidates:
        candidates = [Fraction(1,i) for i in range(1,1001) if L<Fraction(1,i)<R]
    if not candidates:
        return (L+R)/2
    return min(candidates,key=lambda s:max(s/R,L/s))

for k in range(5,11):
    for r in (2*k-2,2*k-1):
        C = rows(k,r)
        d = (r-1)//2
        roots = []
        for j,c in enumerate(C):
            p = poly(c,flip=True)
            iso = p.intervals(eps=sp.Rational(1,10**18))
            if sum(m for _,m in iso)<p.degree() or any(b<0 for (a,b),m in iso):
                print("Bad limiting row",k,r,j,c,iso)
                witness(k,r,j,C)
                break
            if len(iso)!=d or any(a<=0 or m!=1 for (a,b),m in iso):
                print("Degree drop, multiple or boundary root",k,r,j,c,iso)
                break
            roots.append([(Fraction(a),Fraction(b)) for (a,b),m in iso])
        if len(roots)!=k+1:
            continue
        bounds = [(max(rr[i][1] for rr in roots),min(rr[i+1][0] for rr in roots))
                  for i in range(d-1)]
        if any(L>=R for L,R in bounds):
            print("No strict common gaps",k,r,[i+1 for i,(L,R) in enumerate(bounds) if L>=R])
            continue
        cuts = [cut(L,R) for L,R in bounds]
        margins = [min((-1)**i*signed_value(c,t) for c in C)
                   for i,t in enumerate([Fraction(0)]+cuts)]
        assert min(margins)>0 and min(c[-1] for c in C)>0
        directions = []
        for i in range(d):
            seq = [rr[i] for rr in roots]
            directions.append('+' if all(a[1]<b[0] for a,b in zip(seq,seq[1:])) else
                              '-' if all(a[0]>b[1] for a,b in zip(seq,seq[1:])) else '*')
        print("CERT",k,r,"interior t=-z:",','.join(map(str,cuts)),
              "movement by j (near zero first):",''.join(directions),flush=True)
        if k==5:
            print("endpoint rows",C[0],C[-1],"minimum signed integers at 0,cuts,leading",
                  margins+[min(c[-1] for c in C)])
```
