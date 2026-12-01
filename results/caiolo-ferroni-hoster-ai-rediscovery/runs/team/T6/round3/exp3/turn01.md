```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, lcm, prod
import sympy as S

C = (2, 3, 5)
R = (7, 8, 9)
E = (1, 4, 16, 64, 256)
t, u = S.symbols("t u")
types = sorted((a for a in product(*(range(c+1) for c in C)) if sum(a) < 9), key=sum)
below = {b: [a for a in types if a != b and all(x <= y for x, y in zip(a, b))]
         for b in types}

@cache
def compute(n):
    mult = [{(a, b): (1 if a == c else comb(ni if b == c else b, a))
             for b in range(c+1) for a in range(b+1)} for c, ni in zip(C, n)]

    def count(a, b):
        return prod(m[x, y] for m, x, y in zip(mult, a, b))

    F = {(0, 0, 0): [1]}

    def recur(k, terms, want_h=False):
        delta = [0]*(k+2)
        shifted = [0]*(k+1)
        for a, m in terms:
            d = k-sum(a)
            w = (-1)**d * m
            for j, v in enumerate(F[a]):
                v *= w
                delta[j] -= v
                delta[j+d+1] += v
                if want_h:
                    shifted[j+d] += v
        f = []
        acc = 0
        for v in delta[:-1]:
            acc += v
            f.append(acc)
        assert f == f[::-1]
        if not want_h:
            return f
        h = [x+y for x, y in zip(f, shifted)]
        assert h.pop() == 0 and h == h[::-1]
        return h

    for b in types[1:]:
        F[b] = recur(sum(b), ((a, count(a, b)) for a in below[b]))
    out = {}
    for r in R:
        terms = [(a, count(a, C)) for a in types if sum(a) < r]
        h = recur(r, terms, True)
        mu_top = -sum(m * (-1)**sum(a) *
                      prod(comb(n[i]-1, C[i]-1) for i in range(3) if a[i] == C[i])
                      for a, m in terms)
        assert h[0] == (-1)**r * mu_top > 0
        D = r-1
        rem = h.copy()
        g = []
        for j in range(D//2+1):
            v = rem[j]
            g.append(v)
            for i in range(D-2*j+1):
                rem[j+i] -= v*comb(D-2*j, i)
        assert not any(rem)
        out[r] = tuple(h), tuple(g)
    return out

def sgn(v):
    return 1 if v > 0 else -1 if v < 0 else 0

def variations(seq):
    seq = [v for v in seq if v]
    return sum(a != b for a, b in zip(seq, seq[1:]))

def sturm(g):
    p = S.Poly.from_list(g[::-1], t, domain=S.QQ)
    sf = p.sqf_part()
    chain = sf.sturm()
    signs = [sgn(q.LC()) for q in chain]
    return (p.degree(), sf.degree(),
            variations([s*(-1)**q.degree() for s, q in zip(signs, chain)]),
            variations([sgn(q.nth(0)) for q in chain]), variations(signs))

def sizes(excess):
    return tuple(c+e for c, e in zip(C, excess))

grid = [sizes(e) for e in product(E, repeat=3)]
for r in R:
    stats, worst = Counter(), None
    for n in grid:
        h, g = compute(n)[r]
        d, ds, vm, vz, vp = sturm(g)
        stats[d, ds, vm, vz, vp] += 1
        if vm-vz != ds or vz-vp:
            print("FAIL", r, n, "H", h, "Gamma", g,
                  "nonnegative-axis or nonreal deficit", ds-(vm-vz), "Sturm", (vm,vz,vp))
        if min(g) > 0:
            for i in range(1, d):
                ratio = Fraction(g[i-1]*g[i+1]*comb(d,i)**2,
                                 g[i]**2*comb(d,i-1)*comb(d,i+1))
                if worst is None or ratio > worst[0]:
                    worst = ratio, n, i
    print("GRID", r, "(degree,sqfree degree,V-,V0,V+):", dict(stats),
          "max normalized adjacent Newton ratio, n, index:", worst)
    print("smallest grid point H and Gamma:", compute(grid[0])[r])

# On the specified slice use u=s-1. Each flag's multiplicity has degree
# at most four in n3: choose the largest proper subset in the third block first.
values = [compute((18, 4, 6+i))[7][1] for i in range(5)]
G = [S.Poly(S.interpolate([(i, vs[j]) for i, vs in enumerate(values)], u), u)
     for j in range(4)]
for s in (16, 64, 256):
    assert tuple(p.eval(s-1) for p in G) == compute((18,4,5+s))[7][1]
scale = lcm(*(int(S.denom(v)) for p in G for v in p.all_coeffs()))
rows = [tuple(int(scale*p.nth(i)) for i in range(5)) for p in G]
Q = sum(v*u**i*t**j for j, row in enumerate(rows) for i, v in enumerate(row))
disc = S.Poly(S.discriminant(Q, t), u)
print("SLICE u=s-1, scale*Gamma, scale =", scale, "rows=t^j, columns=u^i:", rows)
print("scaled discriminant: degree, positive coeff count, least coeff, constant, leading:",
      disc.degree(), sum(1 for v in disc.all_coeffs() if v > 0),
      min(disc.all_coeffs()), disc.TC(), disc.LC())
if min(disc.all_coeffs()) <= 0 or min(rows[-1]) < 0 or rows[-1][0] <= 0:
    print("nonnegative-axis roots of discriminant:", disc.intervals(inf=0))
    print("nonnegative-axis degree drops:", G[-1].intervals(inf=0))

# Try a stronger certificate on the same H3 family. In the tensor Newton
# basis prod_i binom(s_i-1,k_i), the coefficient polynomials B_k(t) are
# mixed forward differences. Fixed alternating signs shared by every B_k
# give a root in each interval for EVERY integer block excess >= 1.
K = list(product(*(range(c) for c in C)))
zero = (0, 0, 0)
points = sorted({Fraction(a,b) for a in range(1,65) for b in range(1,65)})
for r in R:
    d = (r-1)//2
    B = {}
    for k in K:
        v = [0]*(d+1)
        for ell in product(*(range(x+1) for x in k)):
            m = (-1)**(sum(k)-sum(ell))*prod(comb(x,y) for x,y in zip(k,ell))
            g = compute(tuple(c+1+y for c,y in zip(C,ell)))[r][1]
            for j, gj in enumerate(g):
                v[j] += m*gj
        B[k] = tuple(v)
    for n in grid:
        w = {k: prod(comb(ni-c-1, ki) for ni,c,ki in zip(n,C,k)) for k in K}
        assert tuple(sum(w[k]*B[k][j] for k in K) for j in range(d+1)) == compute(n)[r][1]
    active = [k for k in K if any(B[k])]
    endpoints = all(min(B[k][0], B[k][-1]) >= 0 for k in K) and min(B[zero][::d]) > 0
    best = {0: (0, ())}
    for q in points:
        a, b = q.numerator, q.denominator
        weights = [(-a)**j*b**(d-j) for j in range(d+1)]
        vals = [sum(x*y for x,y in zip(B[k],weights)) for k in active]
        for j in range(d-1, 0, -1):
            sign = (-1)**j
            if (j-1 in best and sign*vals[0] > 0 and all(sign*v >= 0 for v in vals)):
                cost, prev = best[j-1]
                cand = (cost+a+b, prev+(q,))
                if j not in best or cand < best[j]:
                    best[j] = cand
    print("ALL-EXCESSES", r, "endpoint signs valid:", endpoints,
          "nonzero Newton polynomials:", len(active), "of", len(K))
    if d-1 not in best:
        print("No full common separator found in rational search; stages:", sorted(best))
        continue
    for j, q in enumerate(best[d-1][1], 1):
        a,b = q.numerator,q.denominator
        vals = {k: (-1)**j*sum(v*(-a)**i*b**(d-i) for i,v in enumerate(B[k])) for k in active}
        print("t =", -q, "signed denominator-cleared evaluations: minimum, B000, strictly positive count:",
              min(vals.values()), vals[zero], sum(v > 0 for v in vals.values()))
    print("endpoint minima over active B_k (constant, leading):",
          min(B[k][0] for k in active), min(B[k][-1] for k in active))
```
