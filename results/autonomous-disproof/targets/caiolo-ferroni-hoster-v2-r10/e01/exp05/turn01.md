```python
from itertools import product
from math import comb, prod
import sympy as sp

# A coordinate 4 denotes a full block. Capping its size at 4 does
# not change rank: c(S union {i}) <= c(S) + 4.
cap = [0 if s == 0 else 4 if s.bit_count() == 1 else
       6 if s.bit_count() == 2 and s != 12 else 8 for s in range(16)]
assert all(cap[a] + cap[b] >= cap[a | b] + cap[a & b]
           for a, b in product(range(16), repeat=2))
assert all(cap[a] <= cap[a | b] for a, b in product(range(16), repeat=2))

def rank(v):
    return min(cap[s] + sum(v[i] for i in range(4) if not (s >> i & 1))
               for s in range(16))

flats = []
for v in product(range(5), repeat=4):
    r = rank(v)
    if all(v[i] == 4 or rank(v[:i] + (v[i]+1,) + v[i+1:]) > r
           for i in range(4)):
        flats.append((r, v))
flats.sort()
assert flats[0] == (0, (0,)*4) and flats[-1] == (8, (4,)*4)
pred = [[j for j, (q, u) in enumerate(flats) if q < r
         and all(a <= b for a, b in zip(u, v))] for r, v in flats]
print("Flat types by rank:", [sum(q == r for q, _ in flats) for r in range(9)])

def weights(m, n):
    sizes = (m, m, n, n)
    lookup = [[[comb(s if b == 4 else b, s if a == 4 else a)
                for a in range(b+1)] for b in range(5)] for s in sizes]
    return [[(j, prod(lookup[i][v[i]][flats[j][1][i]] for i in range(4)))
             for j in js] for (_, v), js in zip(flats, pred)]

def gamma(m, n, verify=False):
    edges = weights(m, n)
    flags = []
    for (r, v), incoming in zip(flats, edges):
        f = [1] + [0]*((1 << max(0, r-1))-1)
        for j, weight in incoming:
            q = flats[j][0]
            if q:
                bit = 1 << (q-1)
                for mask, a in enumerate(flags[j]):
                    f[bit | mask] += weight*a
        flags.append(f)
    beta = flags[-1].copy()
    for k in range(7):
        for mask in range(128):
            if mask & (1 << k):
                beta[mask] -= beta[mask ^ (1 << k)]
    assert min(beta) >= 0
    g = tuple(sum(beta[127 ^ S] for S in range(64)
                  if not (S & (S << 1)) and S.bit_count() == k)
              for k in range(4))
    if verify:
        # Direct kernel check. A=sign(zeta^rev), B=sign(zeta),
        # kappa*=A^{-1}B, H*=((B-xA)/(1-x))^{-1}A.
        for x in range(2, 10):
            F = []
            for (r, v), incoming in zip(flats, edges):
                F.append(1 if r == 0 else -sum(
                    w*F[j]*(-1)**(r-flats[j][0]) *
                    sum(x**i for i in range(r-flats[j][0]+1))
                    for j, w in incoming))
            H = F[-1] + sum(w*F[j]*(-x)**(8-flats[j][0])
                            for j, w in edges[-1])
            assert H == sum(g[k]*x**k*(1+x)**(7-2*k) for k in range(4))
    return g

def disc(g):
    d, c, b, a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

grid = {(i, j): gamma(4+i, 4+j, verify=(i == j == 0))
        for i, j in product(range(7), repeat=2)}
U, V, t = sp.symbols("U V t")  # U=m-4, V=n-4
def basis(z):
    return [sp.Poly(prod(z-k for k in range(i))/sp.Integer(sp.factorial(i)),
                    U, V, domain=sp.QQ) for i in range(7)]
BU, BV = basis(U), basis(V)
G, newtons = [], []
for k in range(4):
    P = sp.Poly(0, U, V, domain=sp.QQ)
    N = []
    for i, j in product(range(7), repeat=2):
        a = sum((-1)**(i+j-p-q)*comb(i,p)*comb(j,q)*grid[p,q][k]
                for p in range(i+1) for q in range(j+1))
        if a:
            P += a*BU[i]*BV[j]
            N.append((i, j, a))
    G.append(P)
    newtons.append(N)

for m, n in [(4,4), (4,16), (11,13), (31,5), (10,100)]:
    g = gamma(m, n, verify=(m,n) in [(4,16), (11,13)])
    assert tuple(p.eval({U:m-4, V:n-4}) for p in G) == g
    print("m,n =", (m,n), "gamma ascending =", g, "discriminant =", disc(g))

T = sp.Poly(t, t, domain=sp.QQ)
W = T*T + 8*T + 12  # n-4=(t+4)^2-4
ray = disc([sum((a*T**i*W**j for (i,j), a in p.terms()), 0*T) for p in G])

def isolate(p):
    # Descartes gives an exact empty isolation when all nonzero
    # coefficients have the same sign and the constant is nonzero.
    if p.TC() > 0 and min(p.coeffs()) > 0:
        return []
    return p.intervals(inf=0, eps=sp.Rational(1,8))

print("Ray: degree, constant, leading, roots at shifted t>=0:",
      ray.degree(), ray.TC(), ray.LC(), isolate(ray))
D = disc(G)
dc = D.coeffs()
print("D(m,n) in shifted powers: bidegree, total degree, nonzero terms,"
      " negative terms, least nonzero coefficient, constant:",
      D.degree_list(), D.total_degree(), len(dc), sum(1 for c in dc if c < 0),
      min(dc), D.eval({U:0,V:0}))
for n in (4, 5, 10, 16, 64, 1000):
    p = disc([g.eval(V, n-4) for g in G])
    print("n =", n, "D(4,n) sign =", sp.sign(p.TC()),
          "roots in m-4>=0:", isolate(p))
print("Shifted gamma: (bidegree, total degree, nonzero terms, least coefficient)",
      [(g.degree_list(), g.total_degree(), len(g.coeffs()), min(g.coeffs()))
       for g in G])
if any(c < 0 for c in dc):
    print("Newton coefficients (i,j,value) for gamma_0 through gamma_3:", newtons)
    hits = [(m,n) for m in range(4,101) for n in range(4,101)
            if disc(tuple(sum(a*comb(m-4,i)*comb(n-4,j) for i,j,a in N)
                          for N in newtons)) < 0]
    if hits:
        m,n = hits[0]
        g = gamma(m,n,verify=True)
        print("Verified counterexample:", m,n,g,disc(g))
```
