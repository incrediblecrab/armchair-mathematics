```python
from functools import cache
from math import prod, factorial
from fractions import Fraction
import sympy as sp

stable = [S for S in range(32) if not (S & (S << 1))]
W = [[sum((-1)**(6-k-T.bit_count()) for S in stable
          if S.bit_count() == k and not (S & T))
      for k in range(4)] for T in range(64)]

@cache
def setup(q):
    p = [q**i for i in range(7)]
    C = q**15 * prod(x-1 for x in p[1:])
    w = {}
    for T in range(1,64):
        r = [i+1 for i in range(6) if T & (1<<i)]
        den = prod(p[b]-p[j] for a,b in zip([0]+r,r) for j in range(a,b))
        assert C % den == 0
        v = w.setdefault((r[0],r[-1]),[0]*4)
        for k in range(4):
            v[k] += C//den * W[T][k]
    return p,C,w

def gamma(q,Y,Z):
    p,C,w = setup(q)
    g = [C*a for a in W[0]]
    py = pz = 1
    for m in range(1,7):
        py *= Y-p[m-1]
        pz *= Z-p[m-1]
        u = py-pz
        for t in range(m,7):
            for k,a in enumerate(w[m,t]):
                g[k] += a*u
            u *= Y-p[t]
    return g

def disc(g):
    a,b,c,d = g
    return (b*c)**2 - 4*a*c**3 - 4*b**3*d - 27*(a*d)**2 + 18*a*b*c*d

def example(q,n,s):
    C = setup(q)[1]
    g = gamma(q,q**n,q**s)
    assert all(v % C == 0 for v in g)
    g = tuple(v//C for v in g)
    return (q,n,s),g,disc(g)

for s in (0,1,6):
    print("example (q,n,s), ascending gamma, discriminant:",example(2,7,s),flush=True)

fields = sorted({int(p)**a for p in sp.primerange(2,65) for a in range(1,7)
                 if p**a <= 64} | {101,256,1024})
bad = []
count = 0
least = None
for q in fields:
    for n in range(7,22):
        for s in range(n):
            g = gamma(q,q**n,q**s)
            assert min(g)>0
            D = disc(g)
            if D <= 0 and len(bad)<3:
                bad.append(example(q,n,s))
            ratio = Fraction(D,(g[1]*g[2])**2)
            if least is None or ratio < least[0]:
                least = ratio,(q,n,s)
            count += 1
print("grid",fields,"n=7..21, all s; cases:",count,"first D<=0:",bad,
      "min normalized D:",least,flush=True)

# Interpolate C^4 D at U=0,...,24. The exact degree bound is 24.
# U=Y/Y0-1; geometric values are U=q^j-1 for j>=0.
U = sp.Symbol("U")
def ray(q,c):
    Y0 = q**max(7,c or 0)
    vals = [disc(gamma(q,Y0*(1+i),1 if c is None else (Y0//q**c)*(1+i)))
            for i in range(26)]
    P = sp.Poly(0,U,domain=sp.QQ)
    basis = sp.Poly(1,U,domain=sp.QQ)
    for j in range(25):
        P += basis * sp.Rational(vals[0],factorial(j))
        basis *= sp.Poly(U-j,U)
        vals = [b-a for a,b in zip(vals,vals[1:])]
    assert vals == [0]
    return P.clear_denoms(convert=True)[1].primitive()[1]

for q in (2,3,4,5,8,16,64):
    positive = []
    remaining = []
    for c in (None,1,2,3,4,5,6,7,8,12,24):
        D = ray(q,c)
        if D.eval(0)>0 and min(D.all_coeffs())>=0:
            positive.append(c)
            continue
        roots = D.intervals(inf=0,eps=sp.Rational(1,100))
        largest = max([b for (a,b),m in roots]+[0])
        j = 0
        checks = []
        while True:
            u = q**j-1
            checks.append((u,int(sp.sign(D.eval(u)))))
            if u>largest:
                break
            j += 1
        remaining.append((c,roots,checks))
    print("q",q,"positive throughout Y>=Y0 (None=undeleted):",positive,
          "other rays (c, root brackets in U, power signs):",remaining,flush=True)
```
