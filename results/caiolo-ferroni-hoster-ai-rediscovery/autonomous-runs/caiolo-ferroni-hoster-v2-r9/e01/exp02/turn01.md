```python
from math import comb, gcd
from fractions import Fraction
from sympy import primerange

def gaussians(r, p):
    G = [[0] * (r + 1) for _ in range(r + 1)]
    for n in range(r + 1):
        G[n][0] = 1
        for j in range(1, n + 1):
            G[n][j] = G[n-1][j] + p**(n-j) * G[n-1][j-1]
    return G

def incidence(Z):
    # M is the rank-aggregated Mobius matrix. H[i] is H* from rank i to top.
    r = len(Z) - 1
    H = [None] * r + [[1]]
    for i in reversed(range(r)):
        M = [0] * (r + 1)
        M[i] = 1
        h = [0] * (r-i)
        for j in range(i+1, r+1):
            M[j] = -sum(M[k]*Z[k][j] for k in range(i,j))
            # Coefficient of x^(k-i) in chi^rev is M[k]*Z[k][j].
            # Division by x-1 gives minus the prefix sums.
            prefix = 0
            for k in range(i,j):
                prefix += M[k]*Z[k][j]
                b = (-1)**(j-i+1) * prefix
                for l, v in enumerate(H[j]):
                    h[k-i+l] += b*v
            assert prefix + M[j] == 0
        assert h == h[::-1]
        H[i] = h
    return H[0]

def gamma(h):
    n = len(h)-1
    a = []
    for k in range(n//2+1):
        a.append(h[k]-sum(v*comb(n-2*j,k-j) for j,v in enumerate(a)))
    return a

assert incidence([[1,4,6,1],[0,1,3,1],[0,0,1,1],[0,0,0,1]]) == [3,11,3]

def parameters(r,p,family):
    G = gaussians(r,p)
    Z = [[G[r-i][j-i] if i <= j else 0 for j in range(r+1)] for i in range(r+1)]
    def at(d):
        for j in range(1,r+1):
            if family == "pencil":
                Z[0][j] = G[r][j]-d*G[r-1][j]+(d-1)*G[r-2][j]
            else:
                Z[0][j] = sum((-1)**s*comb(d,s)*G[r-s][j]
                              for s in range(min(d,r-j)+1))
        h = incidence(Z)
        return gamma(h)
    # The formal pencil value at d=0 is only used for affine interpolation.
    degree = 1 if family == "pencil" else r-1
    rows = [at(d) for d in range(degree+1)]
    diffs = []
    while rows:
        diffs.append(rows[0])
        rows = [[y-x for x,y in zip(a,b)] for a,b in zip(rows,rows[1:])]
    def evaluate(d):
        return [sum(comb(d,s)*v for s,v in enumerate(col) if s <= d)
                for col in zip(*diffs)]
    assert evaluate(p-1) == at(p-1)
    return evaluate

def disc_ratio(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c, b*b
    a,b,c,e = g
    return b*b*c*c-4*a*c**3-4*b**3*e-27*a*a*e*e+18*a*b*c*e, b*b*c*c

primes = list(primerange(2,252)) + [1009,10007]
for r,family in [(6,"pencil"),(7,"pencil"),(7,"evaluation")]:
    total = 0
    best = None
    for p in primes:
        if family == "evaluation" and p < 7:
            continue
        ev = parameters(r,p,family)
        for d in range(1,p):
            g = ev(d)
            assert min(g) > 0
            D,B = disc_ratio(g)
            total += 1
            if D <= 0:
                print("NONPOSITIVE DISCRIMINANT",r,family,p,d,g,D,flush=True)
                if D < 0:
                    raise SystemExit
            if best is None or D*best[1] < best[0]*B:
                best = (D,B,p,d,g)
            if (p,d) in [(2,1),(7,6),(13,12)]:
                print("example",r,family,p,d,"gamma ascending",g,"disc",D)
    D,B,p,d,g = best
    print("summary",r,family,"tested",total,"min normalized discriminant",
          Fraction(D,B),"at",(p,d),"primitive gamma",
          [v//gcd(*g) for v in g],flush=True)
```
