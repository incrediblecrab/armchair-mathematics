```python
from itertools import product
from functools import cache
from math import comb, factorial, prod
import sympy as s

# An 8 in a flat type denotes a full block. Capping its size at 8
# does not affect any rank, since the total rank is at most 8.
d = [0 if J == 0 else 4 if J.bit_count() == 1 else
     6 if J.bit_count() == 2 and J != 12 else 8 for J in range(16)]
assert all(d[I] + d[J] >= d[I | J] + d[I & J]
           for I, J in product(range(16), repeat=2))
assert all(d[I] <= d[I | J] for I, J in product(range(16), repeat=2))
outside = [[k for k in range(4) if not (J >> k) & 1] for J in range(16)]

@cache
def rank(u):
    return min(d[J] + sum(u[k] for k in outside[J]) for J in range(16))

U = sorted((u for u in product((0, 1, 2, 3, 8), repeat=4)
            if all(a == 8 or rank(u[:k] + (a+1,) + u[k+1:]) > rank(u)
                   for k, a in enumerate(u))), key=lambda u: (rank(u), u))
r = list(map(rank, U))
assert U[0] == (0,)*4 and U[-1] == (8,)*4
edges = [[] for _ in U]
for i, u in enumerate(U):
    for j in range(i+1, len(U)):
        v = U[j]
        if all(a <= b for a, b in zip(u, v)):
            gap = r[j] - r[i]
            assert gap > 0
            edges[i].append((j, gap, *zip(u, v)))
print("Flat types by rank:", [r.count(k) for k in range(9)])

# Z_q[u,v] = Z_uv q^(r[v]-r[u]). The sign-twisted reversed
# characteristic kernel is Z_{-x}^{-1} Z_{-1}. Thus the defining
# inversion gives A H* = Z_{-x}, A=(x Z_{-x}-Z_{-1})/(x-1).
# Solve its top column over Z[x]; no division or root approximation.
def gamma(m, n):
    def factors(N):
        return {(a,b): (1 if b == 8 else comb(N-a,b-a))
                for a in (0,1,2,3,8) for b in (0,1,2,3,8) if a <= b}
    M, N = factors(m), factors(n)
    smoothed = {}
    for i in reversed(range(len(U))):
        k = 8-r[i]
        h = [0]*k + [(-1)**k]
        for j, gap, ab, bb, cb, db in edges[i]:
            w = (-1)**(gap+1) * M[ab]*M[bb]*N[cb]*N[db]
            for t, val in enumerate(smoothed[j,gap]):
                h[t] += w*val
        if k:
            assert h[-1] == 0 and h[:-1] == h[:-1][::-1]
        for gap in range(1, r[i]+1):
            smoothed[i,gap] = [sum(h[max(0,t-gap):t+1])
                               for t in range(k+gap+1)]
    g = []
    for t in range(4):
        g.append(h[t] - sum(g[j]*comb(7-2*j,t-j) for j in range(t)))
    return tuple(g)

def disc(g):
    a,b,c,d3 = g  # ascending powers
    return b*b*c*c - 4*a*c**3 - 4*b**3*d3 - 27*a*a*d3*d3 + 18*a*b*c*d3

grid = {(i,j): gamma(8+i,8+j) for i,j in product(range(7),repeat=2)}
for ij in ((0,0),(0,6),(6,0),(6,6)):
    g = grid[ij]
    print("m,n,gamma ascending,discriminant:", *(8+i for i in ij), g, disc(g))
print("Grid discriminant signs:", {int(s.sign(disc(g))) for g in grid.values()})

# A flag chooses nested partial subsets, selecting at most three
# labels per block before it becomes full. Hence bidegree <= (6,6).
X,Y = s.symbols("X Y")  # X=m-8, Y=n-8
def poly(f):
    return s.Poly(f, X, Y, domain=s.QQ)
def bases(z):
    return [poly(prod(z-k for k in range(i))/s.Integer(factorial(i)))
            for i in range(7)]
bx,by = bases(X),bases(Y)
G = [poly(0) for _ in range(4)]
for i,j in product(range(7),repeat=2):
    basis = bx[i]*by[j]
    for k in range(4):
        coeff = sum((-1)**(i+j-a-b)*comb(i,a)*comb(j,b)*grid[a,b][k]
                    for a,b in product(range(i+1),range(j+1)))
        G[k] += basis.mul_ground(coeff)
for m,n in ((8,15),(15,8),(23,37)):
    assert tuple(p.eval({X:m-8,Y:n-8}) for p in G) == gamma(m,n)

D = disc(G)
print("Shifted discriminant: bidegree, total degree, nonzero terms,",
      "negative coefficients, constant, smallest nonzero coefficient:",
      D.degree_list(), D.total_degree(), len(D.terms()),
      sum(c<0 for c in map(int, [])) if False else len([c for c in D.coeffs() if c<0]),
      D.TC(), min(D.coeffs()))

# Try to certify three distinct negative gamma roots uniformly with
# two fixed rational separators, using the shifted coefficient signs.
probes = sorted({s.Rational(a,b) for a in (1,2,3,4,5,8,10)
                 for b in (1,2,3,4,5,8,10,16,32,64,100)})
neg, pos = [], []
for q in probes:
    p = sum((G[k].mul_ground((-q)**k) for k in range(4)),poly(0))
    if p.TC() < 0 and max(p.coeffs()) < 0:
        neg.append(q)
    if p.TC() > 0 and min(p.coeffs()) > 0:
        pos.append(q)
pairs = [(a,b) for a in neg for b in pos if a < b]
if pairs:
    a,b = min(pairs,key=lambda ab: sum(int(q.p+q.q) for q in ab))
    print("Uniform separators: gamma(-a)<0, gamma(-b)>0; a,b =",a,b)
    for k,p in [("g0",G[0]),("g3",G[3])] + [
        (str(-q),sum((G[j].mul_ground((-q)**j) for j in range(4)),poly(0)))
        for q in (a,b)]:
        print(k, "terms, minimum and maximum nonzero coefficients, constant:",
              len(p.terms()),min(p.coeffs()),max(p.coeffs()),p.TC())

if not pairs and min(D.coeffs()) < 0:
    for fixedvar in (X,Y):
        for fixed in (8,9,10,12,16,24,64,256,1024,10**6):
            p = D.eval(fixedvar,fixed-8)
            intervals = ([] if min(p.coeffs()) > 0 else
                         p.intervals(inf=0,eps=s.Rational(1,8)))
            print("Fixed",fixedvar,"+ 8 =",fixed,"nonnegative shifted roots:",intervals)
            tests = {0}
            for (lo,hi),mult in intervals:
                tests.update(max(0,int(t)+j) for t in (lo,hi) for j in (-1,0,1,2))
            for t in sorted(tests):
                if p.eval(t) < 0:
                    m,n = (fixed,t+8) if fixedvar == X else (t+8,fixed)
                    g = gamma(m,n)
                    assert disc(g) == p.eval(t)
                    print("COUNTEREXAMPLE:",m,n,g,disc(g))
                    raise SystemExit
```
