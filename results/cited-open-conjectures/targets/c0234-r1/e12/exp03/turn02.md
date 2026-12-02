```python
from itertools import product
from math import prod
from random import Random
import sympy as sp

p = 11
y = sp.symbols("y")
Y = sp.Poly(y, y, modulus=p)
one = Y**0
rng = Random(2811)

# Inverse search for the same balanced Laplacian, without label restrictions.
# Start with Jf_i = f_{i+1} + d_i*f_i + t_i*f_{i-1}.
# Its transfer product has determinant prod(t_i)=-1. Prescribe trace y^8
# by taking diagonal entries P=y^8-S and S. A monic degree-7 lower-left
# entry R must divide P*S+1. Peel P,R to recover the eight sites.
def degree7_divisors(F):
    _, factors = F.factor_list()
    divs = [one]
    for g, exponent in factors:
        divs = [u*g**j for u in divs
                for j in range(min(exponent, (7-u.degree())//g.degree())+1)]
    return sorted((u for u in divs if u.degree() == 7),
                  key=lambda u: tuple(int(c) % p for c in u.all_coeffs()))

def peel(P, R):
    d, t = [0]*8, [0]*8
    for i in range(7, -1, -1):
        q, rem = P.div(R)
        assert q.degree() == 1 and q.LC() == 1
        d[i] = -int(q.TC()) % p
        if i == 0:
            assert rem.is_zero
            break
        if rem.degree() != i-1:
            return None
        t[i] = -int(rem.LC()) % p
        P, R = R, rem.monic()
    t[0] = -pow(prod(t[1:]), -1, p) % p
    return d, t

def search():
    divisors = peeled = 0
    for trial in range(1, 1001):
        coeff = [rng.randrange(1,p)] + [rng.randrange(p) for _ in range(6)]
        S = sp.Poly.from_list(coeff, gens=y, modulus=p)
        P = Y**8-S
        for R in degree7_divisors(P*S+one):
            divisors += 1
            dt = peel(P, R)
            if dt is None:
                continue
            peeled += 1
            d,t = dt
            # A nowhere-zero periodic Jf=0 lets diag(f)^(-1) J diag(f)
            # be written as a Laplacian with all rates nonzero.
            for prev in range(1,p):
                f = [prev, 1]
                for i in range(8):
                    f.append((-d[i]*f[-1]-t[i]*f[-2]) % p)
                if f[-2:] != f[:2] or 0 in f:
                    continue
                f = f[1:9]
                a = [-t[i]*f[i-1]*pow(f[i],-1,p) % p for i in range(8)]
                b = [-f[(i+1)%8]*pow(f[i],-1,p) % p for i in range(8)]
                print("trial, degree-7 divisors tested, complete peelings:",
                      trial, divisors, peeled)
                print("S,R descending:",
                      coeff, [int(c)%p for c in R.all_coeffs()])
                print("d,t,f:", d,t,f)
                return a,b
    return None

result = search()
if result is None:
    print("No candidate from the 1000 sampled S; unrestricted search incomplete.")
else:
    a,b = result
    L = sp.zeros(8)
    for i in range(8):
        L[i,i], L[i,(i-1)%8], L[i,(i+1)%8] = a[i]+b[i], -a[i], -b[i]
    cp = [int(c)%p for c in L.charpoly().all_coeffs()]
    print("a,b:", a,b)
    print("products, characteristic coefficients:", (prod(a)%p,prod(b)%p),cp)
    assert (prod(a)+prod(b))%p == 0 and cp == [1]+[0]*8

    e = [v for pair in zip(a,b) for v in pair]
    h = [1]
    for v in e[:-1]:
        h.append(pow(v*h[-1],-1,p))
    assert e[-1]*h[-1]*h[0]%p == p-1
    print("h:", h)

    l,r = [0]*29,[0]*29
    vertices = []
    for step, inc in enumerate(h+[-v for v in h]):
        side = step%2
        moving,fixed = (l,r) if side == 0 else (r,l)
        moving[0] = (moving[0]+inc)%p
        for i in range(2,29):
            rhs = r[0]*l[i-2] if i%4 >= 2 else l[0]*r[i-2]
            moving[i] = (rhs-fixed[i])%p
            if side == 0 and i == 2:
                l[1] = l[2]
        assert l[1] == l[2] and r[1] == 0
        vertices.append((side,tuple(moving)))

    residuals = []
    for j in range(32):
        (sl,u),(sv,v) = vertices[j],vertices[(j+1)%32]
        assert sl != sv
        left,right = (u,v) if sl == 0 else (v,u)
        for i in range(2,29):
            rhs = right[0]*left[i-2] if i%4 >= 2 else left[0]*right[i-2]
            residuals.append((left[i]+right[i]-rhs)%p)
    check = (not any(l+r), len(set(vertices)),
             sum(v == vertices[j-2] for j,v in enumerate(vertices)),
             residuals.count(0),len(residuals))
    print("zero-edge return, distinct vertices, cyclic backtracks, zero/total residuals:", check)
    assert check == (True,32,0,864,864)
```
