```python
from functools import cache
from itertools import product
from math import comb
from collections import Counter
import sympy as sp

fields = (2, 3, 5, 11, 31, 101)
m = sp.symbols("m")
small = sorted(((i, k) for i in range(3) for k in range(6-i)), key=sum)
large = [(3, j) for j in range(4)]
top = (3, 3)

@cache
def gb(n, k, z):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gb(n-1, k-1, z) + z**k * gb(n-1, k, z)

@cache
def fixed_span(p, mult, j, k):
    return sum(gb(j, h, p) * (-1)**(j-h) * p**comb(j-h, 2)
               * comb(mult * ((p**h-1)//(p-1)), k) for h in range(j+1))

def lower_counts(p, q, mult):
    low = {}
    for i, k in small:
        low[i, k] = {(h, l): gb(i, h, q)*comb(k, l)
                     for h in range(i+1) for l in range(k+1) if (h, l) != (i, k)}
    for _, j in large:
        row = {(3, h): gb(j, h, p) for h in range(j)}
        for i, k in small:
            count = gb(3, i, q) * sum(gb(j, s, p)*fixed_span(p, mult, s, k)
                                       for s in range(j+1) if i+k < 3+s)
            assert count >= 0
            if count:
                row[i, k] = count
        low[3, j] = row
    return low

def gamma_T(low):
    # F*T = I. Each row of low counts subflats in ONE fixed upper flat.
    F = {}
    for v, row in low.items():
        rank = sum(v)
        a = [int(rank == 0)] + [0]*rank
        for w, count in row.items():
            d = rank-sum(w)
            assert d > 0
            scale = (-1)**(d+1)*count
            for b, c in enumerate(F[w]):
                for e in range(b, b+d+1):
                    a[e] += scale*c
        F[v] = a
    H = F[top][:]
    for w, count in low[top].items():
        d = 6-sum(w)
        for e, c in enumerate(F[w]):
            H[e+d] += (-1)**d * count*c
    A = H[0]
    B = H[1]-5*A
    C = H[2]-10*A-3*B
    assert H == [A, 5*A+B, 10*A+3*B+C, 10*A+3*B+C, 5*A+B, A, 0]
    return (A, B, C)

def flag_certificate(low):
    @cache
    def f(v, mask):
        if not mask:
            return 1
        r = mask.bit_length()
        return sum(n*f(w, mask ^ (1 << (r-1))) for w, n in low[v].items()
                   if sum(w) == r)
    def h(mask):
        return sum((-1)**((mask ^ u).bit_count()) * f(top, u)
                   for u in range(32) if u & mask == u)
    skips = (0, 1, 2, 4, 8, 5, 9, 10)
    terms = tuple(h(31 ^ s) for s in skips)
    return (terms[0], sum(terms[1:5]), sum(terms[5:])), terms

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    return out

basis = [sp.Poly(1, m, domain=sp.QQ)]
for k in range(1, 6):
    basis.append(basis[-1]*sp.Poly((m-k)/k, m, domain=sp.QQ))

root_stats, degrees = Counter(), Counter()
delta_min = [None]*11
minimum_at_one = None
hits, root_details = [], []
for p, q in product(fields, repeat=2):
    rows = []
    for mult in range(1, 7):
        low = lower_counts(p, q, mult)
        g = gamma_T(low)
        gflag, terms = flag_certificate(low)
        assert g == gflag and min(g) > 0
        rows.append(g)
        if (p, q, mult) == (2, 2, 1):
            print("Fano/Fano, m=1: gamma, eight flag-h terms, D:",
                  g, terms, g[1]**2-4*g[0]*g[2])
    polys = [sum((c*b for c, b in zip(differences(list(col)), basis)),
                 sp.Poly(0, m, domain=sp.QQ)) for col in zip(*rows)]
    A, B, C = polys
    assert tuple(g.eval(7) for g in polys) == gamma_T(lower_counts(p, q, 7))
    D = B*B-4*A*C
    degrees[tuple(g.degree() for g in (*polys, D))] += 1
    at_one = (D.eval(1), p, q, rows[0])
    if minimum_at_one is None or at_one < minimum_at_one:
        minimum_at_one = at_one
    ds = differences([D.eval(k) for k in range(1, 12)])
    delta_min = [v if old is None else min(old, v) for old, v in zip(delta_min, ds)]

    intervals = D.intervals(eps=sp.Rational(1, 32), inf=1)
    root_stats[sum(n for _, n in intervals)] += 1
    tests = {1}
    for (a, b), _ in intervals:
        # Width < 1: the integer(s) bordering either end test both sides;
        # if a root is an integer, also test its immediate neighbors.
        for endpoint in (a, b):
            tests.update(int(sp.floor(endpoint))+i for i in (-1, 0, 1, 2))
    if intervals:
        root_details.append((p, q, intervals))
    for k in sorted(t for t in tests if t >= 1):
        if D.eval(k) < 0:
            low = lower_counts(p, q, k)
            g, terms = flag_certificate(low)
            assert g == gamma_T(low) == tuple(v.eval(k) for v in polys)
            hits.append((p, q, k, g, terms, D.eval(k)))
            break

print("degrees (A,B,C,D) -> number of pairs:", dict(degrees))
print("root multiplicities on [1,infinity) -> number of pairs:", dict(root_stats))
print("isolators for pairs with admissible real roots:", root_details)
print("negative-discriminant integer witnesses (p,q,m,gamma,flag terms,D):", hits)
print("minimum D(1), p, q, gamma:", minimum_at_one)
print("minima over field pairs of forward differences Delta^k D(1), k=0..10:", delta_min)
```
