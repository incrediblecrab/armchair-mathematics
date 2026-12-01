```python
from itertools import product
from math import comb, factorial, gcd
from fractions import Fraction
from collections import Counter
import sympy as sp

I = range(4)
box = list(product(range(5), repeat=4))  # 4 encodes a full block
f = [0 if not J else 2 if J.bit_count() == 1 else
     3 if J.bit_count() == 2 and J != 12 else 4 for J in range(16)]
assert all(f[J] + f[K] >= f[J | K] + f[J & K]
           for J, K in product(range(16), repeat=2))

def rank(s, k):
    return min(k*f[J] + sum(s[i] for i in I if not (J >> i & 1))
               for J in range(16))

R = {s: rank(s, 2) for s in box}

# Independent rank check: maximize the size of the union of two disjoint
# independent sets of the unscaled natural matroid within each count vector.
ind = [s for s in product(range(3), repeat=4) if rank(s, 1) == sum(s)]
sums = {tuple(x+y for x, y in zip(a, b)) for a in ind for b in ind}
union = {}
for s in box:
    union[s] = max([sum(s) if s in sums else 0] +
                   [union[s[:i] + (s[i]-1,) + s[i+1:]] for i in I if s[i]])
assert union == R

flats = sorted((s for s in box if all(
    s[i] == 4 or R[s[:i] + (s[i]+1,) + s[i+1:]] > R[s] for i in I
)), key=lambda s: (R[s], s))
ids = {s: j for j, s in enumerate(flats)}
ranks = [R[s] for s in flats]
assert ranks.count(0) == ranks.count(8) == 1
rows = []
for u in flats:
    edges = []
    for s in product(*(range(x+1) for x in u)):
        if s != u and s in ids:
            assert R[s] < R[u]
            edges.append((ids[s], *(5*x+y for x, y in zip(u, s))))
    rows.append(edges)
print("Flat types by rank:", sorted(Counter(ranks).items()), flush=True)

def binoms(K):
    return [0 if y > x else 1 if y == 4 else comb(K if x == 4 else x, y)
            for x, y in product(range(5), repeat=2)]

def compute(m, n, independent_H=False):
    M, N = binoms(m), binoms(n)
    flags, mu, aug = [[1]], [1], [[1]]
    for r, edges in zip(ranks[1:], rows[1:]):
        v = [1] + [0]*((1 << (r-1))-1)
        mob = 0
        if independent_H:
            F, extra = [0]*(r+1), [0]*(r+1)
        for j, ab, bb, cb, db in edges:
            w = M[ab]*M[bb]*N[cb]*N[db]
            k = ranks[j]
            mob -= w*mu[j]
            if k:
                offset = 1 << (k-1)
                for mask, value in enumerate(flags[j]):
                    v[offset+mask] += w*value
            if independent_H:
                # Propositions 4.6 and 4.7, without flag h-vectors.
                gap = r-k
                signed = (-1)**gap*w
                for i, value in enumerate(aug[j]):
                    z = signed*value
                    extra[i+gap] += z
                    for e in range(gap+1):
                        F[i+e] -= z
        flags.append(v)
        mu.append(mob)
        if independent_H:
            aug.append(F)
    h = flags[-1].copy()
    for i in range(7):
        bit = 1 << i
        for mask in range(128):
            if mask & bit:
                h[mask] -= h[mask ^ bit]
    assert min(h) >= 0
    g = [0]*4
    for A in range(64):
        if not (A & (A << 1)):
            g[A.bit_count()] += h[127 ^ A]
    assert g[0] == abs(mu[-1])
    if independent_H:
        H = tuple(x+y for x, y in zip(F, extra))
        assert H == tuple(sum(g[i]*comb(7-2*i, j-i) for i in range(4)
                              if 0 <= j-i <= 7-2*i) for j in range(9))
        print("Independent H* coefficients", (m, n), H[:-1])
    return tuple(g)

def disc(g):
    a, b, c, d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

grid = {(i,j): compute(4+i, 4+j, (i,j) == (0,0))
        for i,j in product(range(7), repeat=2)}
for ij in [(0,0), (0,6), (6,0), (6,6)]:
    g = grid[ij]
    print("Corner m,n,gamma,discriminant:", *(4+k for k in ij), g, disc(g))
for ij, g in grid.items():
    if g[-1] and disc(g) < 0:
        compute(4+ij[0], 4+ij[1], True)

u,v = sp.symbols("u v")
P = lambda expr: sp.Poly(expr, u, v, domain=sp.ZZ)
def falling(x):
    out = [P(1)]
    for i in range(6):
        out.append(out[-1]*P(x-i))
    return out

U,V = falling(u), falling(v)
L = factorial(6)**2
G = [P(0) for _ in range(4)]
newton = {}
for i,j in product(range(7), repeat=2):
    weights = [(a,b,(-1)**(i+j-a-b)*comb(i,a)*comb(j,b))
               for a,b in product(range(i+1), range(j+1))]
    diffs = tuple(sum(w*grid[a,b][k] for a,b,w in weights) for k in range(4))
    newton[i,j] = diffs
    basis = U[i]*V[j]*(L//(factorial(i)*factorial(j)))
    for k in range(4):
        G[k] += basis*diffs[k]
common = gcd(L, *(int(p.content()) for p in G))
G = [p.exquo_ground(common) for p in G]
L //= common
for ij in [(0,0), (6,6), (9,13), (21,0), (0,19)]:
    g = grid[ij] if ij in grid else compute(4+ij[0], 4+ij[1])
    assert [int(p.eval({u:ij[0], v:ij[1]})) for p in G] == [L*x for x in g]

D = disc(G)
def stats(name, p, den):
    coeff = list(map(int, p.coeffs()))
    const = Fraction(int(p.coeff_monomial((0,0))), den)
    print(name, "bidegree", p.degree_list(), "total degree", p.total_degree(),
          "nonzero", len(coeff), "negative", sum(x<0 for x in coeff),
          "least nonzero", Fraction(min(coeff), den), "constant", const)
    return min(coeff) > 0 and const > 0

def newton_positive(p, den):
    # x^i = sum_j j! S(i,j) binom(x,j).
    d = int(max(p.degree_list()))
    T = [[0]*(d+1) for _ in range(d+1)]
    T[0][0] = 1
    for i in range(1,d+1):
        for j in range(1,i+1):
            T[i][j] = j*(T[i-1][j] + T[i-1][j-1])
    out = {}
    for (i,j), c in p.terms():
        for a,b in product(range(i+1), range(j+1)):
            out[a,b] = out.get((a,b),0) + int(c)*T[i][a]*T[j][b]
    vals = [x for x in out.values() if x]
    print("  Newton: nonzero", len(vals), "negative", sum(x<0 for x in vals),
          "least nonzero", Fraction(min(vals), den))
    return min(vals)>0 and out[(0,0)]>0

ok = {}
for name, p, den in [(f"gamma{k}", g, L) for k,g in enumerate(G)] + [
        ("discriminant", D, L**4)]:
    ok[name] = stats(name, p, den) or newton_positive(p, den)
print("Certified on quadrant:", ok, flush=True)

# Look for a short root-location certificate using two fixed rationals.
coeff = [p.as_dict() for p in G]
vectors = [tuple(int(c.get(e,0)) for c in coeff) for e in set().union(*coeff)]
ratios = {Fraction(i,j) for i,j in product(range(1,33), repeat=2)}
signs = {1:[], -1:[]}
for z in ratios:
    i,j = z.numerator,z.denominator
    vals = [a*j**3-b*i*j*j+c*i*i*j-d*i**3 for a,b,c,d in vectors]
    at0 = sum(grid[0,0][k]*(-i)**k*j**(3-k) for k in range(4))
    if max(vals)<=0 and at0<0:
        signs[-1].append(z)
    elif min(vals)>=0 and at0>0:
        signs[1].append(z)
pairs = [(p,q) for p in signs[-1] for q in signs[1] if p<q]
if pairs:
    p,q = min(pairs, key=lambda pair: (sum(a.numerator+a.denominator for a in pair),pair))
    print("Common separators: Gamma(-p)<0<Gamma(-q), p,q =", p,q)
    for z,sgn in [(p,-1),(q,1)]:
        i,j = z.numerator,z.denominator
        poly = sum((G[k]*((-i)**k*j**(3-k)) for k in range(4)),P(0))
        stats(f"{sgn}*Gamma(-{z})", sgn*poly, L*j**3)
if not (ok["gamma3"] and ok["discriminant"]):
    print("Nonzero Newton gamma vectors for exact slice reconstruction:")
    print({ij:g for ij,g in newton.items() if any(g)})
```
