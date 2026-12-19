```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import prod

M = 7
N = 2*M + 1

def partitions(n, cap=None):
    if n == 0:
        yield ()
        return
    for j in range(min(n, n if cap is None else cap), 0, -1):
        for rest in partitions(n-j, j):
            yield (j,) + rest

def sp(b):
    h = b//2
    return 3**(h*h) * prod(3**(2*i)-1 for i in range(1, h+1))

# D is the square-class bit of the determinant of the quadratic form.
def orth(b, D):
    if not b:
        return 1
    h = b//2
    if b % 2:
        return 2*sp(2*h)
    sign = (-1)**((h+D) % 2)
    return 2*3**(h*(h-1))*(3**h-sign)*prod(3**(2*i)-1 for i in range(1,h))

def eiglines(b, D, radical):
    if not b:
        return 0
    h = b//2
    sign = (-1)**((h+D) % 2)
    count = 3**(b-1) + (sign*3**h if b%2 else -sign*3**(h-1))
    return count*3**radical//2

# Wall's signed unipotent partitions for each of the two eigenvalues.
# Label an odd block length by the quadratic form on its middle layer.
primary = defaultdict(list)
for n in range(N+1):
    for lam in partitions(n):
        mult = Counter(lam)
        if any(j%2 == 0 and b%2 for j,b in mult.items()):
            continue
        odds = sorted(j for j in mult if j%2)
        S = sum(sum(j >= i for j in lam)**2 for i in range(1,n+1))
        dimC = (S-sum(mult[j] for j in odds))//2
        dimred = sum(b*(b-1 if j%2 else b+1)//2 for j,b in mult.items())
        for bits in product(range(2), repeat=len(odds)):
            D = dict(zip(odds,bits))
            disc = sum((j//2)*b + D[j] if j%2 else (j*b)//2
                       for j,b in mult.items()) % 2
            c = 3**(dimC-dimred)*prod(orth(b,D[j]) if j%2 else sp(b)
                                      for j,b in mult.items())
            b = mult.get(1,0)
            fixed = eiglines(b,D.get(1,0),len(lam)-b)
            label = tuple((j,k,D.get(j)) for j,k in sorted(mult.items()))
            primary[n].append((disc,c,fixed,label))

# Nonlinear primary factors: L = paired reciprocal factors, U = self-reciprocal.
# e is a primitive-generator exponent in the cyclic torus of order 3^d +/- 1.
types = []
for d in range(1,M+1):
    for unitary in (False,True):
        size = 3**d + (1 if unitary else -1)
        seen = set()
        for e in range(size):
            if e in seen:
                continue
            orbit = {e}
            x = 3*e % size
            while x not in orbit:
                orbit.add(x)
                x = 3*x % size
            inv = {(-v)%size for v in orbit}
            seen.update(orbit | inv)
            if unitary:
                if len(orbit) != 2*d:
                    continue
            elif len(orbit) != d or orbit == inv:
                continue
            label = ('U' if unitary else 'L',d,e)
            options = []
            t = 3**d
            for k in range(1,M//d+1):
                for lam in partitions(k):
                    mult = Counter(lam)
                    S = sum(sum(j >= i for j in lam)**2 for i in range(1,k+1))
                    c = t**(S-sum(b*b for b in mult.values()))
                    for b in mult.values():
                        c *= t**(b*(b-1)//2)*prod(t**i-((-1)**i if unitary else 1)
                                                   for i in range(1,b+1))
                    options.append((d*k,((d+unitary)*k)%2,e*k%2,c,(label,lam)))
            types.append((d,options))

residual = defaultdict(list)
def enumerate_residual(start,rank,disc,spin,c,label):
    residual[rank].append((disc,spin,c,label))
    for i in range(start,len(types)):
        d,options = types[i]
        if rank+d > M:
            break
        for rk,D,s,cc,part in options:
            if rank+rk <= M:
                enumerate_residual(i+1,rank+rk,disc^D,spin^s,c*cc,label+(part,))
enumerate_residual(0,0,0,0,1,())

threshold = Fraction(89,325)
for m in range(3,M+1):
    n = 2*m+1
    omega = sp(2*m)//2
    O = 4*omega
    hist = Counter()
    retained = []
    for r in range(m+1):
        for minus in range(0,n-2*r+1,2):  # determinant +1
            plus = n-2*r-minus
            for dp,cp,fp,lp in primary[plus]:
                for dm,cm,fm,lm in primary[minus]:
                    for dr,sr,cr,lr in residual[r]:
                        if dp^dm^dr != m%2 or dm^sr:  # ambient disc, trivial spinor
                            continue
                        c = cp*cm*cr
                        assert O % c == 0
                        f = fp+fm
                        hist[f] += O//c
                        if m == 3 and not f:
                            retained.append((lp,lm,lr,c))
    degree = (3**(2*m)+3**m)//2
    assert sum(hist.values()) == omega
    assert sum(f*v for f,v in hist.items()) == omega
    assert hist[degree] == 1
    delta = Fraction(hist[0],omega)
    print("m, degree, |G|, derangements, delta, gap:",m,degree,omega,hist[0],delta,delta-threshold)
    if m == 3:
        print("fixed-line histogram:", sorted(hist.items()))
        print("retained O-classes: (+primary, -primary, residual, |C_O|); weight 4/|C_O|")
        for row in retained:
            print(row)
```
