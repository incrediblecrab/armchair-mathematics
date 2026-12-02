```python
from itertools import product
from math import comb, factorial, gcd, lcm, prod
from fractions import Fraction
from collections import Counter
import numpy as np
import sympy as sp

b = (3, 5, 5, 5, 3)
lo = (1, 3, 6, 9, 12)
hi = (3, 6, 8, 11, 12)
start = (0,) + lo[:-1]
assert tuple(e-s for s, e in zip(start, hi)) == b

def rank(a):
    # Match points from left to right to the earliest unoccupied eligible slot.
    used = matched = 0
    for q, s, e in zip(a, start, hi):
        used = max(used, s)
        take = min(q, e-used)
        used += take
        matched += take
    return matched

shape = tuple(q+1 for q in b)
R = np.full(shape, -1, dtype=int)
for a in np.ndindex(shape):
    k = rank(a)
    if all(a[i] == b[i] or rank(a[:i]+(a[i]+1,)+a[i+1:]) > k
           for i in range(5)):
        R[a] = k
print("Flat types by rank:", np.bincount(R[R >= 0], minlength=13).tolist(), flush=True)

# For each coordinate, states 0,...,b-1 are partial counts, whereas
# b,...,2b-1 are full blocks of the indicated size. All Newton-grid
# evaluations can then share a single binomial zeta transform.
dims = tuple(2*q for q in b)
ranks = R[np.ix_(*(np.minimum(np.arange(2*q), q) for q in b))].ravel()
rows = [np.flatnonzero(ranks == k) for k in range(13)]
N = len(ranks)

def down_zeta(a):
    a = a.reshape(dims + (a.shape[-1],))
    for axis, q in enumerate(b):
        v = np.moveaxis(a, axis, 0)
        for y in range(2*q-1, 0, -1):
            for z in range(min(y, q)):
                c = comb(y, z)
                if c == 1:
                    v[y] += v[z]
                else:
                    v[y] += c*v[z]
    return a.reshape(N, -1)

# Z[h] sums the gamma vector of F*_{0,W} over rank-h subflats W.
# In gamma coordinates [d+1]_x has coefficient (-1)^j C(d-j,j).
Z = []
for k in range(13):
    ix = rows[k]
    top = k == 12
    degree = k-int(top)
    f = np.zeros((len(ix), degree//2+1), dtype=object)
    if k == 0:
        f[:, 0] = 1
    for h in range(k):
        d = k-h
        p = d-int(top)
        lower = Z[h][ix]
        for j in range(p//2+1):
            c = (-1)**(d+1+j)*comb(p-j, j)
            f[:, j:j+lower.shape[1]] += c*lower
    if not top:
        vals = np.zeros((N, f.shape[1]), dtype=object)
        vals[ix] = f
        Z.append(down_zeta(vals))
del Z
assert len(rows[12]) == prod(b)
grid = f.reshape(b+(6,))
base = tuple(map(int, grid[(0,)*5]))
C = grid.copy()
for i, q in enumerate(b):
    v = np.moveaxis(C, i, 0)
    for h in range(1, q):
        v[h:] = v[h:] - v[h-1:-1]
coeff = {v: tuple(map(int, C[v])) for v in np.ndindex(b) if any(C[v])}
assert coeff[(0,)*5] == base

def evaluate(n):
    return tuple(sum(g[j]*prod(comb(s-q, u) for s,q,u in zip(n,b,v))
                     for v,g in coeff.items()) for j in range(6))

for v in [(2,4,4,4,2), (1,0,3,2,0), (0,2,0,0,1)]:
    assert evaluate(tuple(p+u for p,u in zip(b,v))) == tuple(grid[v])

# A block's largest partial subset in a flag has size <= b_i-1.
# Choosing that subset is the only factor depending on n_i; all later
# full states are forced. Hence the interpolated box is a degree bound.
print("Nonzero Newton vectors:", len(coeff), "by total degree:",
      sorted(Counter(map(sum, coeff)).items()))
print("Minima by gamma coefficient over nonzero vectors:",
      tuple(min(g[j] for g in coeff.values()) for j in range(6)))
print("Gamma supports:", Counter(tuple(i for i,c in enumerate(g) if c)
                                for g in coeff.values()))
print("Baseline gamma:", base, flush=True)

def at(g, s):
    a, d = s.numerator, s.denominator
    return sum(c*(-a)**i*d**(5-i) for i,c in enumerate(g))

gs = list(coeff.values())
cuts0 = tuple(map(Fraction, ("1/512","1/32","3/16","1")))
def margins(cuts):
    return [min((-1)**j*at(g,s) for g in gs) for j,s in enumerate(cuts,1)]
print("Suggested cut minima:", margins(cuts0))
cuts = cuts0
if min(margins(cuts)) <= 0:
    candidates = sorted({Fraction(a, 2**k) for a in range(1,33)
                         for k in range(14)})
    runs = []
    for s in candidates:
        vals = [at(g,s) for g in gs]
        sign = 1 if min(vals)>0 else -1 if max(vals)<0 else 0
        if sign:
            if not runs or runs[-1][0] != sign:
                runs.append((sign, []))
            runs[-1][1].append(s)
    if runs and runs[0][0] == 1:
        runs = runs[1:]
    if len(runs) >= 4:
        cuts = tuple(min(xs,key=lambda s:(s.denominator,s.numerator))
                     for _,xs in runs[:4])
print("Selected cuts:", tuple(map(str,cuts)), "minima:", margins(cuts), flush=True)

x = sp.Symbol("x")
def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)), x, domain=sp.QQ)
    S = P.sqf_part()
    chain = S.sturm()
    def variations(signs):
        v = [int(sp.sign(a)) for a in signs if a]
        return sum(a != b for a,b in zip(v,v[1:]))
    return S.degree(), tuple(variations(signs) for signs in (
        [p.LC()*(-1)**p.degree() for p in chain],
        [p.eval(0) for p in chain], [p.LC() for p in chain]))

def hstar(g):
    return tuple(sum(c*comb(11-2*j,i-j) for j,c in enumerate(g)
                     if 0 <= i-j <= 11-2*j) for i in range(12))
for n in [b, (10,5,348,54,3), (3,131,5,5,1027)]:
    g = evaluate(n)
    H = hstar(g)
    print("Finite sizes", n, "gamma", g, "H* ascending first half", H[:6],
          "square-free degree and Sturm variations", sturm(H), flush=True)

def primitive(p):
    d = gcd(*p)
    return tuple(c//d for c in p)

# Determine each coefficient's m-degree separately before taking the
# upper hull. Zero weights below mean the block stays at its base size.
nonnegative = all(min(g) >= 0 for g in gs)
if nonnegative:
    denom = prod(factorial(q-1) for q in b)
    for amp in [(1,1,1,1,1), (2,1,3,1,2)]:
        terms = [(v, tuple(c*(denom//prod(factorial(u) for u in v))*
                           prod(a**u for a,u in zip(amp,v)) for c in g))
                 for v,g in coeff.items()]
        slopes, degrees, edge_cache, bad = Counter(), Counter(), {}, []
        for w in product(range(4), repeat=5):
            if not any(w):
                continue
            ds, lc = [-1]*6, [0]*6
            for v, g in terms:
                if any(u and not h for u,h in zip(v,w)):
                    continue
                d = sum(u*h for u,h in zip(v,w))
                for j,c in enumerate(g):
                    if c and d >= ds[j]:
                        lc[j] = c if d > ds[j] else lc[j]+c
                        ds[j] = d
            assert min(ds) >= 0
            hull = []
            for j in range(6):
                while len(hull) >= 2:
                    a,c = hull[-2:]
                    if (ds[c]-ds[a])*(j-c) > (ds[j]-ds[c])*(c-a):
                        break
                    hull.pop()
                hull.append(j)
            degrees[max(ds)] += 1
            for a,c in zip(hull,hull[1:]):
                s = Fraction(ds[a]-ds[c], c-a)
                slopes[s] += 1
                edge = primitive(tuple(lc[j] if ds[j]+s*j == ds[a]+s*a else 0
                                       for j in range(a,c+1)))
                if edge not in edge_cache:
                    if len(edge)==6 and all((-1)**i*at(edge,q)>0
                                           for i,q in enumerate(cuts,1)):
                        good = edge[0]>0 and edge[-1]>0
                    else:
                        sd,(vm,v0,vp) = sturm(edge)
                        good = sd == len(edge)-1 == vm-v0
                    edge_cache[edge] = good
                if not edge_cache[edge] and len(bad)<4:
                    bad.append((w,str(s),edge,sturm(edge)))
            if w in [(1,0,0,0,0),(0,0,1,0,0),(1,1,1,1,1),(1,0,3,2,0)]:
                print("Ray", amp, w, "degrees", ds,
                      "primitive leading coefficients", primitive(tuple(lc)))
        print("Amplitude", amp, "1023 rays; rescaling exponents", dict(slopes),
              "distinct primitive edge polynomials", len(edge_cache),
              "failures", sum(not ok for ok in edge_cache.values()),
              "first leads", bad, flush=True)
else:
    print("Negative Newton coefficients: leading cancellations require separate treatment.")
```
