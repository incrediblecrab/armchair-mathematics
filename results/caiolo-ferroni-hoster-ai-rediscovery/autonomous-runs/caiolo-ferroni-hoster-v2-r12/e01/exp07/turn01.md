```python
from collections import defaultdict
from functools import cache
from fractions import Fraction
from math import prod, factorial, gcd
import sympy as sp

# Theorem 4.9: W[T][k] is the coefficient of f(T) in gamma_k.
stable = [S for S in range(32) if not (S & (S << 1))]
W = [[sum((-1)**(6-k-T.bit_count()) for S in stable
          if S.bit_count() == k and not (S & T))
      for k in range(4)] for T in range(64)]

@cache
def setup(q):
    p = [q**i for i in range(7)]
    C = q**15 * prod(p[i]-1 for i in range(1,7))
    weights = defaultdict(lambda: [0]*4)
    for T in range(1,64):
        ranks = [j+1 for j in range(6) if T >> j & 1]
        den = prod(p[b]-p[j] for a,b in zip([0]+ranks,ranks)
                   for j in range(a,b))
        assert C % den == 0
        v = weights[ranks[0],ranks[-1]]
        for k in range(4):
            v[k] += (C//den)*W[T][k]
    return p,C,weights

def scaled_gamma(q,Y,Z):
    p,C,weights = setup(q)
    g = [C*w for w in W[0]]
    py = pz = 1
    for m in range(1,7):
        py *= Y-p[m-1]
        pz *= Z-p[m-1]
        u = py-pz
        for t in range(m,7):
            v = weights[m,t]
            for k in range(4):
                g[k] += u*v[k]
            u *= Y-p[t]
    return g

def gamma(q,n,s):
    C = setup(q)[1]
    g = scaled_gamma(q,q**n,q**s)
    assert all(v % C == 0 for v in g)
    return tuple(v//C for v in g)

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

fields = sorted({p**a for p in sp.primerange(2,65) for a in range(1,7)
                 if p**a <= 64} | {101,256,1024,2**32})
bad = []
count = 0
minimum = None
for q in fields:
    for n in range(7,22):
        for s in range(n):
            g = gamma(q,n,s)
            assert min(g) > 0
            D = disc(g)
            count += 1
            if D <= 0 and len(bad) < 4:
                bad.append((q,n,s,g,D))
            ratio = Fraction(D,(g[1]*g[2])**2)
            if minimum is None or ratio < minimum[0]:
                minimum = ratio,(q,n,s)
print("grid:",fields,"n=7..21, all s; cases",count,"first D<=0:",bad)
print("smallest D/(gamma1*gamma2)^2:",minimum[1],float(minimum[0]))
for s in (0,1,6):
    g = gamma(2,7,s)
    print("q=2 n=7 s=",s,"G ascending:",g,"D:",disc(g))

# Compute the entire discriminant polynomial on a fixed-codimension ray.
# Parameter U = Y/q^max(7,c) - 1; admissible U are q^j-1 for j>=0.
# c=None denotes no deletion, Z=1.
U = sp.Symbol("U")
def ray(q,c):
    Y0 = q**max(7,c or 0)
    vals = [scaled_gamma(q,Y0*(1+i),1 if c is None else
                         (Y0//q**c)*(1+i)) for i in range(7)]
    polys = []
    for col in zip(*vals):
        v = list(col)
        f, basis = sp.Poly(0,U), sp.Poly(1,U)
        for j in range(7):
            assert v[0] % factorial(j) == 0
            f += basis*(v[0]//factorial(j))
            basis *= sp.Poly(U-j,U)
            v = [b-a for a,b in zip(v,v[1:])]
        polys.append(f)
    h = gcd(*(int(f.content()) for f in polys))
    polys = [f.exquo_ground(h) for f in polys]
    return disc(polys).primitive()[1]

for q in (2,3,4,5,8,16,64):
    summaries = []
    for c in (None,1,2,3,4,5,6,7,8,12,24):
        D = ray(q,c)
        if all(v >= 0 for v in D.all_coeffs()) and D.eval(0)>0:
            summaries.append((c,D.degree(),"+"))
        else:
            brackets = D.intervals(inf=0,eps=sp.Rational(1,100))
            powers = []
            j = 0
            upper = max([b for (a,b),m in brackets]+[0])
            while q**j-1 <= upper or not powers:
                powers.append((j,sp.sign(D.eval(q**j-1))))
                j += 1
            powers.append((j,sp.sign(D.eval(q**j-1))))
            summaries.append((c,D.degree(),brackets,powers))
    print("ray q=",q,"(c,degree,+ means positive on all U>=0):",summaries)
```
