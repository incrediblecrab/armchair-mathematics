```python
from math import comb, prod
from fractions import Fraction
from itertools import permutations
from collections import defaultdict
import sympy as S
from sympy.polys.rings import ring

R, u, v = ring("u,v", S.ZZ)  # u=1/q, v=1/(n-1)
one, zero = R.one, R.zero

def gaussians(m, w):
    rows = [[one]]
    for i in range(1, m + 1):
        p = rows[-1]
        rows.append([one] + [p[a-1] + w**a*p[a] for a in range(1, i)] + [one])
    return rows

A, B = gaussians(7, u), gaussians(2, v)
h = {}
for i in range(8):
    for j in range(3):
        p = [one] + [zero] * max(0, i+j-1)
        for a in range(i+1):
            for b in range(j+1):
                d = i+j-a-b
                if d < 2:
                    continue
                w = A[i][a]*B[j][b]
                for k, c in enumerate(h[a,b]):
                    for ell in range(1, d):
                        p[k+ell] += w*c
        assert p == p[::-1]
        h[i,j] = p

p = h[7,2][:]
g = []
for k in range(5):
    c = p[k]
    g.append(c)
    for ell in range(9-2*k):
        p[k+ell] -= comb(8-2*k, ell)*c
assert not any(p) and g[0] == one

def at(f, q, m):
    return sum(Fraction(int(c), q**i*m**j) for (i,j),c in f.items())

def sample(q, n):
    z = S.Symbol("z")
    co = [at(f,q,n-1)*q**21*(n-1) for f in g]
    assert all(c.denominator == 1 for c in co)
    co = list(map(int, co))
    pol = S.Poly.from_list(co[::-1], gens=z)
    print("sample q,n =", q,n, "unnormalized gamma ascending =",co,
          "isolating intervals =",pol.intervals())

sample(2,5)
sample(2,3)

# Use the monic reciprocal of G: its Hermite matrix has polynomial entries.
# Check the leading coefficient of G separately so that degree drops are visible.
power = [4*one]
for k in range(1,7):
    power.append(-sum((g[j]*power[k-j] for j in range(1,min(4,k-1)+1)),zero)
                 - (k*g[k] if k <= 4 else zero))

def hermite_minor(k):
    det = zero
    for s in permutations(range(k)):
        inv = sum(s[i]>s[j] for i in range(k) for j in range(i+1,k))
        det += (-1)**inv * prod((power[i+s[i]] for i in range(k)), start=one)
    return det

def stats(f):
    return (len(f), sum(c<0 for c in f.values()), min(map(int,f.values())))

def shifted_stats(f):
    # Numerator after u=1/(2+s), v=1/(2+t); ascending powers in s,t.
    I = max(i for i,j in f)
    J = max(j for i,j in f)
    mid = defaultdict(int)
    for (i,j), c in f.items():
        for k in range(I-i+1):
            mid[k,j] += int(c)*comb(I-i,k)*2**(I-i-k)
    out = defaultdict(int)
    for (k,j), c in mid.items():
        for l in range(J-j+1):
            out[k,l] += c*comb(J-j,l)*2**(J-j-l)
    return (I,J), stats({a:c for a,c in out.items() if c}), out[0,0]

def diagonal(f):
    out = defaultdict(int)
    for (i,j),c in f.items():
        out[i+2*j,0] += int(c)
    return {a:c for a,c in out.items() if c}

certs = [("gamma4",g[4])] + [("D"+str(k),hermite_minor(k)) for k in range(1,5)]
print("gamma at u=v=0:", [int(f.get((0,0),0)) for f in g])
for name,f in certs:
    diag = diagonal(f)
    lead = min(diag)
    print(name, "diagonal lowest (exponent,coefficient) =", (lead[0],diag[lead]),
          "shifted diagonal (degrees,(nonzero,negative,min),constant) =", shifted_stats(diag))
for name,f in certs:
    print(name, "bivariate raw (nonzero,negative,min) =", stats(f),
          "shifted (degrees,(nonzero,negative,min),constant) =", shifted_stats(f))
```
