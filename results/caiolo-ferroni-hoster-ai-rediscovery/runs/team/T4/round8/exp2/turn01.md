```python
from itertools import product, combinations_with_replacement, permutations
from math import prod, comb
from fractions import Fraction
from sympy import ZZ, Poly, symbols, oo
from sympy.polys.rings import ring

types = sorted(((s, a) for s in (0, 1) for a in product(range(3), repeat=3)
                if not s or any(a)), key=lambda T: T[0] + sum(T[1]))
rk = [s + sum(a) for s, a in types]
assert len(types) == 53 and rk[0] == 0 and rk[-1] == 7

def incidence(qs):
    same = [((1,0,0), (1,1,0), (1,q+1,1)) for q in qs]
    mixed = [((1,0,0), (1,q,0), (1,q*(q+1),q*q)) for q in qs]
    below = [[] for _ in types]
    for j, (s, a) in enumerate(types):
        for i, (t, b) in enumerate(types[:j]):
            if t > s or rk[i] >= rk[j]:
                continue
            tables = same if s == t else mixed
            factors = [tables[k][a[k]][b[k]] for k in range(3)]
            if all(factors):
                below[j].append((i, prod(factors)))
    return below

def gamma(below):
    flags = []
    for j in range(len(types)):
        f = [0] * (1 << max(0, rk[j]-1))
        f[0] = 1
        for i, n in below[j]:
            if i == 0:
                continue
            bit = 1 << (rk[i]-1)
            for mask, value in enumerate(flags[i]):
                f[bit | mask] += n * value
        flags.append(f)
    h = flags[-1][:]
    for k in range(6):
        for m in range(64):
            if m & (1 << k):
                h[m] -= h[m ^ (1 << k)]
    g = [0]*4
    for s in range(32):
        if not (s & (s << 1)):
            g[s.bit_count()] += h[63 ^ s]
    return tuple(g)

def disc(g):
    a,b,c,d = g
    bc, ad = b*c, a*d
    return bc**2 + (18*bc-27*ad)*ad - 4*((a*c)*(c*c)+(b*d)*(b*b))

def chow(g):
    return tuple(sum(g[i]*comb(6-2*i, j-i) for i in range(4)
                     if 0 <= j-i <= 6-2*i) for j in range(7))

# Independent of the flag transform: invert the incidence-count matrix,
# then group Theorem 4.1 by the penultimate flat.
def mobius_chow(below):
    n = len(types)
    mu = [[0]*n for _ in range(n)]
    H = []
    for j in range(n):
        mu[j][j] = 1
        for k, count in below[j]:
            for i in range(k+1):
                mu[i][j] -= mu[i][k]*count
        h = [0]*max(1,rk[j])
        h[0] = (-1)**rk[j] * mu[0][j]
        for i in range(j):
            gap = rk[j]-rk[i]
            if gap < 2 or not mu[i][j]:
                continue
            weight = (-1)**gap * mu[i][j]
            for k, v in enumerate(H[i]):
                for shift in range(1,gap):
                    h[k+shift] += weight*v
        H.append(h)
    return tuple(H[-1])

orders = (2,3,4,5,8,9,16,25,64,125)
rows = []
checked = []
for qs in combinations_with_replacement(orders, 3):
    inc = incidence(qs)
    g = gamma(inc)
    D = disc(g)
    assert g[0] == prod(qs)**3-prod(qs)
    rows.append((qs,g,D))
    if qs in ((2,2,2),(2,3,125),(4,9,25),(125,125,125)) or D <= 0 or min(g) <= 0:
        H = mobius_chow(inc)
        assert H == chow(g)
        checked.append(qs)
        if D <= 0 or min(g) <= 0:
            x = symbols("x")
            P = Poly.from_list(H[::-1], x).sqf_part()
            print("suspect",qs,g,D,H,"sqf degree/real/positive",
                  P.degree(),P.count_roots(-oo,oo),P.count_roots(0,oo))
print("grid total / all g positive and D positive",
      len(rows),sum(min(g)>0 and D>0 for _,g,D in rows))
print("Mobius cross-checks",checked)
print("222: gamma, H*, disc",rows[0][1],chow(rows[0][1]),rows[0][2])
scaled = [(Fraction(D,g[1]**2*g[2]**2),qs) for qs,g,D in rows]
print("grid extrema D/(g1*g2)^2",min(scaled),max(scaled),flush=True)

R,u,v,w = ring("u,v,w", ZZ)
raw = gamma(incidence((u,v,w)))
assert raw[0] == (u*v*w)**3-u*v*w
for p in raw:
    assert all(p.get(e,0) == c for mon,c in p.items() for e in permutations(mon))
def ev(p, vals):
    return sum(int(c)*prod(v**i for v,i in zip(vals,m)) for m,c in p.items())
assert all(tuple(ev(p,qs) for p in raw) == g for qs,g,_ in rows)
print("raw G, symmetric monomial basis: exponent partition -> (g0,g1,g2,g3)")
for m in sorted(set().union(*(set(p) for p in raw))):
    if m[0] >= m[1] >= m[2]:
        print(m,tuple(int(p.get(m,0)) for p in raw))
rawD = disc(raw)

# Substitute in the four gamma coefficients first; the discriminant
# commutes with substitution. Verify its values against the grid.
forms = (2+u, 2+u+v, 2+u+v+w)
maxexp = max(max(m) for p in raw for m in p)
powers = [[f**i for i in range(maxexp+1)] for f in forms]
def shift(p):
    return sum((c * powers[0][i]*powers[1][j]*powers[2][k]
                for (i,j,k),c in p.items()), R.zero)
shifted = tuple(shift(p) for p in raw)
shiftD = disc(shifted)
print("raw disc terms, total degree",len(rawD),max(map(sum,rawD)))
for label,p in zip(("g0","g1","g2","g3","disc"),(*shifted,shiftD)):
    cs = list(p.values())
    print("shifted",label,"terms, degree, minimum nonzero coefficient, negatives, constant:",
          len(cs),max(map(sum,p)),min(cs),sum(c<0 for c in cs),p.get((0,0,0),0))
for qs,g,D in rows:
    a,b,c = qs
    vs = (a-2,b-a,c-b)
    assert ev(shiftD,vs) == D
print("shifted discriminant matches all grid values")
```
