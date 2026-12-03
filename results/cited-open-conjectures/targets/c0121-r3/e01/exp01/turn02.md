```python
from collections import defaultdict
from itertools import product
from math import comb
import sympy as sp

# Check the change of variables on the three individual factors, before taking powers.
u, v, w, V, W = sp.symbols("u v w V W")
old = (1+u+u*v, 1+v+v*w, 1+w+w*u)
new = ((1+u)*(1+u*V), 1+(1+u+W)*V, 1+W)
for a, b in zip(old, new):
    assert sp.cancel(a.subs({v:(1+u)*V, w:W/(1+u)}, simultaneous=True)-b) == 0
print("All three factor identities verified.")

# Test the resulting real-stable representation independently by integer polynomial
# multiplication. H is a product of linear forms, all with nonnegative coefficients:
# D(u) = (1+u)^(r+k-j) [y^(r+s-j) z^k] (y+u)^r (y+1+u+z)^s (1+z)^t.
gens = (u,v,w)
U,Y,Z = [sp.Poly(x, *gens, domain=sp.ZZ) for x in gens]
orig = (1+U+U*Y, 1+Y+Y*Z, 1+Z+Z*U)
stable = (Y+U, Y+1+U+Z, 1+Z)
powers = [[p**n for n in range(6)] for p in (*orig,*stable)]

def slices(P):
    out = defaultdict(dict)
    for (i,j,k), c in P.terms():
        out[j,k][i] = int(c)
    return out

def times_binomial(row, n):
    out = defaultdict(int)
    for i,c in row.items():
        for d in range(n+1):
            out[i+d] += c*comb(n,d)
    return dict(out)

checks = neg = 0
for r,s,t in product(range(6), repeat=3):
    D = slices(powers[0][r]*powers[1][s]*powers[2][t])
    H = slices(powers[3][r]*powers[4][s]*powers[5][t])
    for j,k in product(range(r+s+1),range(s+t+1)):
        d, h = D[j,k], H[r+s-j,k]
        e = r+k-j
        assert times_binomial(d,max(0,-e)) == times_binomial(h,max(0,e))
        checks += 1
        neg += bool(d) and e < 0
        if (r,s,t,j,k) in [(1,1,1,1,1),(1,2,1,2,0)]:
            print((r,s,t,j,k), "D =", sp.factor(sum(c*u**i for i,c in d.items())),
                  "prefactor exponent =", e)
print("Exact slice identities:", checks, "; nonzero cases with negative prefactor exponent:", neg)
```
