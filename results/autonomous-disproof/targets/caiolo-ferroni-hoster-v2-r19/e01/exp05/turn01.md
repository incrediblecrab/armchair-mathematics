```python
from itertools import product
from math import comb, prod
from collections import Counter
import sympy as sp
from sympy.polys.rings import ring
from sympy import QQ

# Z[i][j] counts flats of type j above one fixed flat of type i.
def model(states, rank, extensions):
    states = sorted(states, key=rank)
    r = list(map(rank, states))
    Z = [[1 if i == j else extensions(s, t) if r[i] < r[j] else 0
          for j, t in enumerate(states)] for i, s in enumerate(states)]
    return r, Z

def U(d, n):
    return model(range(d + 1), int,
                 lambda i, j: 1 if j == d else comb(n - i, j - i))

def plane(q):
    def ext(i, j):
        if j == 3:
            return 1
        return q*q + q + 1 if i == 0 else q + 1
    return model(range(4), int, ext)

def direct(P, Q):
    r, Z = P
    s, W = Q
    return model(product(range(len(r)), range(len(s))),
                 lambda u: r[u[0]] + s[u[1]],
                 lambda u, v: Z[u[0]][v[0]] * W[u[1]][v[1]])

def tr(k, P):
    r, Z = P
    assert k <= max(r)
    return model([i for i in range(len(r)) if r[i] < k] + [None],
                 lambda i: k if i is None else r[i],
                 lambda i, j: 1 if j is None else Z[i][j])

def nested(a, b, c):
    return tr(7, direct(tr(4, direct(U(2, a), U(3, b))), U(4, c)))

def two4(a, b):
    return tr(7, direct(U(4, a), U(4, b)))

def lines(n, b):
    states = [(i, j) for j in range(4) for i in range(7 - 2*j)
              if i + j <= b]
    def ext(u, v):
        if v is None:
            return 1
        i, j = u
        s, t = v
        unused = b - i - j
        ans = 0
        for h in range(i + 1):  # old singletons promoted to full blocks
            f, p = t - j - h, s - i + h
            if min(f, p) >= 0 and f + p <= unused:
                ans += comb(i, h)*comb(unused, f)*comb(unused-f, p)*n**p
        return ans
    return model(states + [None],
                 lambda u: 7 if u is None else u[0] + 2*u[1], ext)

def mixed(q, n):
    return tr(7, direct(direct(plane(q), plane(q)),
                        tr(3, direct(U(2, n), U(2, n)))))

def gamma(P):
    r, Z = P
    assert r[0] == 0 and r[-1] == 7
    levels = [[i for i, v in enumerate(r) if v == k] for k in range(7)]
    dp = [{0: 1}]
    flags = [1]
    for mask in range(1, 64):
        k = mask.bit_length()
        prev = dp[mask ^ (1 << (k-1))]
        row = {j: sum(c*Z[i][j] for i, c in prev.items()) for j in levels[k]}
        dp.append(row)
        flags.append(sum(row.values()))
    for bit in (1, 2, 4, 8, 16, 32):
        for m in range(64):
            if m & bit:
                flags[m] -= flags[m ^ bit]
    g = [0]*4
    for s in range(32):  # Thm 4.9: stable subsets of [5], complement in [6]
        if not (s & (s << 1)):
            g[s.bit_count()] += flags[63 ^ s]
    return tuple(g)

def kernel_value(P, x):  # Independent check from the defining incidence inverse.
    r, Z = P
    # A=(zeta^rev)^sgn, B=zeta^sgn; (B-xA)H*=(1-x)A.
    h = [0]*len(r)
    for i in reversed(range(len(r))):
        h[i] = (-x)**(7-r[i])*Z[i][-1]
        for j in range(i+1, len(r)):
            if Z[i][j]:
                d = r[j]-r[i]
                h[i] -= Z[i][j]*(-1)**d*sum(x**k for k in range(d+1))*h[j]
    return h[0]

def disc(g):
    a, b, c, d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def hvalue(g, x):
    return sum(c*x**i*(1+x)**(6-2*i) for i, c in enumerate(g))

def peval(f, u):
    return sum(c*prod(x**j for x, j in zip(u, k)) for k, c in f.items())

def investigate(name, build, base, degrees):
    grid = list(product(*(range(d+1) for d in degrees)))
    tab = {k: gamma(build(*(a+j for a, j in zip(base, k)))) for k in grid}
    g0 = tab[grid[0]]
    P0 = build(*base)
    assert all(kernel_value(P0, x) == hvalue(g0, x) for x in range(-3, 4))

    # Mixed forward differences, then exact tensor Newton interpolation.
    for i, d in enumerate(degrees):
        for order in range(1, d+1):
            for k in reversed(grid):
                if k[i] >= order:
                    prev = k[:i] + (k[i]-1,) + k[i+1:]
                    tab[k] = tuple(a-b for a, b in zip(tab[k], tab[prev]))
    R, *X = ring(",".join("uvw"[:len(base)]), QQ)
    binpol = []
    for x, d in zip(X, degrees):
        row = [R.one]
        for j in range(1, d+1):
            row.append(row[-1]*(x-j+1)*QQ(1, j))
        binpol.append(row)
    weights = {k: prod(row[j] for row, j in zip(binpol, k)) for k in grid}
    G = [sum((weights[k]*tab[k][i] for k in grid), R.zero) for i in range(4)]
    extra = tuple(d+2+i for i, d in enumerate(degrees))
    p = tuple(a+j for a, j in zip(base, extra))
    assert tuple(peval(f, extra) for f in G) == gamma(build(*p))
    D = disc(G)
    signs = Counter(1 if c > 0 else -1 for c in D.values())
    print(name, "base", base, "gamma", g0, "disc", disc(g0),
          "grid", len(grid), "holdout", p, flush=True)
    print("  shifted discriminant: multidegree",
          tuple(max(k[i] for k in D) for i in range(len(base))),
          "positive/negative monomials", (signs[1], signs[-1]),
          "smallest coefficient", min(D.values()), flush=True)
    if name == "nested":
        print("  gamma Newton coefficients in lexicographic grid order:", list(tab[k] for k in grid))
    if not signs[-1] and disc(g0) > 0:
        print("  strictly positive discriminant on the entire parameter orthant", flush=True)
        return
    # If the global monomial test fails, isolate roots along unbounded rays.
    y = sp.Symbol("y")
    summary = Counter()
    for axis in range(len(base)):
        for fixed in product((0, 1, 5, 32, 1024), repeat=len(base)-1):
            offsets = list(fixed)
            offsets.insert(axis, 0)
            coeff = Counter()
            for k, c in D.items():
                coeff[k[axis]] += c*prod(offsets[j]**k[j] for j in range(len(k)) if j != axis)
            if coeff[0] > 0 and all(c >= 0 for c in coeff.values()):
                summary["positive all along ray"] += 1
                continue
            poly = sp.Poly.from_dict({(j,): QQ.to_sympy(c) for j,c in coeff.items()}, y)
            roots = poly.intervals(inf=0, eps=sp.Rational(1, 4))
            trials = {0, 1}
            for (lo, hi), _ in roots:
                trials.update(range(max(0, int(lo)-1), int(hi)+3))
            for t in sorted(trials):
                if poly.eval(t) < 0:
                    offsets[axis] = t
                    arg = tuple(a+j for a, j in zip(base, offsets))
                    if name == "mixed" and len(sp.factorint(arg[0])) != 1:
                        continue
                    P = build(*arg)
                    g = gamma(P)
                    assert disc(g) == poly.eval(t)
                    assert all(kernel_value(P, x) == hvalue(g, x) for x in range(-3, 4))
                    print("  COUNTEREXAMPLE:", name, arg, "gamma", g, "disc", disc(g), flush=True)
                    return
            summary["isolated ray: "+str(len(roots))+" nonnegative roots"] += 1
    print("  coordinate-ray results:", dict(summary), flush=True)

assert gamma(U(7, 7)) == (1, 114, 720, 272)
investigate("nested", nested, (3, 4, 5), (1, 2, 3))
investigate("two4", two4, (4, 4), (3, 3))
investigate("lines(n,b)", lines, (2, 4), (6, 6))
# q is a formal variable in the incidence counts; actual PG(2,q) needs a prime power.
investigate("mixed", mixed, (2, 2), (6, 2))
```
