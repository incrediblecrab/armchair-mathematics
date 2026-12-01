```python
from math import comb
from functools import cache
from collections import defaultdict
import sympy as sp
from sympy.polys.rings import ring

R, s, q = ring("s,q", sp.ZZ)
zero, one = R.zero, R.one

@cache
def gaussian(n, k, field):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    z = (s, q)[field]
    return gaussian(n-1, k-1, field) + z**k * gaussian(n-1, k, field)

# Order: I_0,...,I_5,A_0,...,A_5. Z acts on functions constant on types.
n = 12
rank = list(range(6)) + list(range(1, 7))
def matrix():
    return [[zero for _ in range(n)] for _ in range(n)]

Z = matrix()
for i in range(6):
    for j in range(i, 6):
        Z[i][j] = gaussian(5-i, j-i, 0)
        Z[i][6+j] = q**(5-j) * gaussian(5-i, j-i, 1)
        Z[6+i][6+j] = gaussian(5-i, j-i, 1)

# Invert the compressed zeta matrix; entries are sums of interval Mobius values.
mu = matrix()
for i in reversed(range(n)):
    mu[i][i] = one
    for j in range(i+1, n):
        mu[i][j] = -sum((Z[i][k]*mu[k][j] for k in range(i+1, j+1)), zero)

# chi^rev = mu^rev Z. Divide its sign twist by x-1 off diagonal
# and solve bar(kappa) H* = -Id for the top column modulo x^3.
H = [[zero for _ in range(3)] for _ in range(n)]
H[-1][0] = one
for i in reversed(range(n-1)):
    for j in range(i+1, n):
        if not Z[i][j]:
            continue
        d = rank[j]-rank[i]
        b = [zero, zero, zero]
        for k in range(i, j+1):
            if mu[i][k] and Z[k][j]:
                e = rank[k]-rank[i]
                term = (-1)**(d+1) * mu[i][k] * Z[k][j]
                for a in range(e, 3):
                    b[a] = b[a] + term
        for a in range(3):
            H[i][a] = H[i][a] + sum((b[c]*H[j][a-c] for c in range(a+1)), zero)

h0, h1, h2 = H[0]
assert h0 == mu[0][-1]
g = (h0, h1-5*h0, h2-3*h1+5*h0)
D = g[1]**2 - 4*g[0]*g[2]

def value(P, S, Q):
    return sum(int(c)*S**a*Q**b for (a,b), c in P.items())

Q = sp.Symbol("Q")
def specialize(P, S):
    return sp.Poly.from_dict(
        {(b,): sum(int(c)*S**a for (a,j), c in P.items() if j == b)
         for b in {j for a,j in P}}, Q, domain=sp.ZZ)

for S in (2, 3, 4):
    assert value(h0, S, S) == S**15
    p = specialize(D, S)
    roots = p.intervals(eps=sp.Rational(1,10000))
    print("s =", S, "D degree, LC:", p.degree(), p.LC(),
          "positive root isolators with multiplicities:",
          [(ab, m) for ab,m in roots if ab[1] > 0],
          "sign at +infinity:", sp.sign(p.LC()))
    print("at q=s^2: h =", tuple(value(a,S,S*S) for a in H[0]),
          "gamma =", tuple(value(a,S,S*S) for a in g), "D =", p.eval(S*S))

print("fixed-s leading terms in q:")
for name,P in zip(("gamma0","gamma1","gamma2","D"), (*g,D)):
    b = max(j for i,j in P)
    print(name, b, sum(int(c)*sp.Symbol("s")**i for (i,j),c in P.items() if j==b))

# Exact coefficient certificate on the whole admissible region:
# expand P(2+u,(2+u)^2+v) by two binomial shifts.
def shifted(P):
    intermediate = defaultdict(int)
    for (a,b), c in P.items():
        for j in range(b+1):
            intermediate[a+2*(b-j),j] += int(c)*comb(b,j)
    out = defaultdict(int)
    for (a,j), c in intermediate.items():
        if c:
            for i in range(a+1):
                out[i,j] += c*comb(a,i)*2**(a-i)
    return {ij:c for ij,c in out.items() if c}

for name,P in zip(("gamma0","gamma1","gamma2","D"), (*g,D)):
    T = shifted(P)
    assert T[0,0] == value(P,2,4)
    assert sum(T.values()) == value(P,3,10)
    neg = [(ij,c) for ij,c in sorted(T.items()) if c < 0]
    print("shift",name,"terms",len(T),"bidegrees",tuple(max(ij[k] for ij in T) for k in (0,1)),
          "constant",T[0,0],"minimum nonzero coefficient",min(T.values()),
          "negative count",len(neg),"first negative",neg[:1])

for S in (2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29,31,32,49,64):
    p = specialize(D,S)
    for m in range(2,17):
        if p.eval(S**m) < 0:
            print("COUNTEREXAMPLE s,m,q:",S,m,S**m,
                  "h:",tuple(value(a,S,S**m) for a in H[0]),"D:",p.eval(S**m))
            break
```
