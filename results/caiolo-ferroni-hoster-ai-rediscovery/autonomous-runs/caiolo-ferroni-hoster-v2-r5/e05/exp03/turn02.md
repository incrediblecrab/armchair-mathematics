```python
from functools import cache
from fractions import Fraction
from math import comb, prod
import sympy as sp

y, t = sp.symbols("y t")  # y = m - 2

@cache
def stir(n, b):
    if b < 0 or b > n:
        return 0
    if n == 0:
        return int(b == 0)
    return b*stir(n-1, b) + stir(n-1, b-1)

@cache
def flats(n, k, b, m):
    counts = [0]*(b+1)
    for u in range(min(n-k, b)+1):
        # Empty zero block; exactly u unmarked singletons.
        ways = comb(n-k, u)*sum(
            (-1)**j*comb(n-k-u, j)*stir(n-u-j, b-u-j)
            for j in range(min(n-k-u, b-u)+1))
        counts[b-u] += ways*m**(n-b)
    for z in range(1, n-b+1):
        choices = k if z == 1 else comb(n, z)
        counts[b] += choices*stir(n-z, b)*m**(n-z-b)
    assert min(counts) >= 0
    return tuple((h, c) for h, c in enumerate(counts) if c)

@cache
def flag(n, k, mask, m):
    if not mask:
        return 1
    d = (mask & -mask).bit_length()
    return sum(c*flag(n-d, h, mask >> d, m)
               for h, c in flats(n, k, n-d, m))

def gamma(r, k, m):
    size = 1 << (r-1)
    beta = [flag(r, k, a, m) for a in range(size)]
    for i in range(r-1):
        bit = 1 << i
        for a in range(size):
            if a & bit:
                beta[a] -= beta[a ^ bit]
    g = [0]*((r+1)//2)
    for s in range(size//2):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[(size-1) ^ s]
    assert g[0] == prod(1+i*m for i in range(r-1))*((r-1)*(m-1)+k)
    return tuple(g)

def interpolate(values):
    p = sp.Poly(0, y, domain=sp.QQ)
    basis = sp.Poly(1, y, domain=sp.QQ)
    for j in range(len(values)):
        p += basis*values[0]
        values = [b-a for a,b in zip(values, values[1:])]
        basis = (basis*sp.Poly(y-j, y, domain=sp.QQ)).mul_ground(sp.Rational(1,j+1))
    return p.set_domain(sp.ZZ)

def variations(values):
    signs = [1 if a > 0 else -1 for a in values if a != 0]
    return sum(a != b for a,b in zip(signs, signs[1:]))

def sturm(row, j):
    p = sp.Poly.from_list([a.eval(j) for a in row[::-1]], t, domain=sp.QQ)
    q = p.sqf_part()
    seq = q.sturm()
    return (p.degree(), q.degree(),
            variations([(-1)**s.degree()*s.LC() for s in seq]),
            variations([s.eval(0) for s in seq]))

def nonnegative_root_boxes(expr):
    p = sp.Poly(expr, y, domain=sp.ZZ)
    assert not p.is_zero
    if p.eval(0) and all(c*p.eval(0) >= 0 for c in p.all_coeffs()):
        return []
    return [ab for ab, _ in p.intervals(inf=0, eps=sp.Rational(1,16))]

for r in (7, 9):
    d = (r-1)//2
    rows = []
    print("rank", r, flush=True)
    for k in range(1, r):
        vals = [gamma(r, k, m) for m in range(2, r+3)]
        row = [interpolate(col[:r]) for col in zip(*vals)]
        assert tuple(a.eval(r) for a in row) == vals[r]
        rows.append(row)
        P = sp.Poly.from_list([a.as_expr() for a in row[::-1]], t, domain=sp.ZZ[y])
        prs = P.subresultants(P.diff())
        assert prs[-1].degree() == 0
        boxes = sorted(set(ab for expr in (P.LC(), P.nth(0), prs[-1].LC())
                              for ab in nonnegative_root_boxes(expr)))
        offsets = {0}
        for a,b in boxes:
            offsets.update(range(max(0, int(sp.floor(a))-1), int(sp.ceiling(b))+2))
        tests = [(j+2, sturm(row, j)) for j in sorted(offsets)]
        print("k", k, "critical y boxes", boxes, "Sturm tests", tests, flush=True)
        for m, (_, sq, left, right) in tests:
            if left-right < sq:
                print("possible deficit", (r,k,m), "G", gamma(r,k,m), flush=True)
        if k in (1, r-1):
            print("  ascending G at m=2:", vals[0], flush=True)

    affine = all((a-2*b+c).is_zero for i in range(2, len(rows))
                 for a,b,c in zip(rows[i], rows[i-1], rows[i-2]))
    print("affine in k:", affine, flush=True)
    checkrows = [rows[0], rows[-1]] if affine else rows
    mats = [[[int(p.nth(j)) for p in row] for j in range(r)] for row in checkrows]
    print("minimum shifted coefficient of [t^0]G and [t^d]G:",
          [min(cs[i] for mat in mats for cs in mat) for i in (0,d)], flush=True)
    base = sp.Poly.from_list([p.eval(0) for p in rows[0][::-1]], t)
    isol = [ab for ab, _ in base.intervals(eps=sp.Rational(1,100000))]
    rats = sorted({Fraction(a,b) for a in range(1,65) for b in range(1,129)},
                  key=lambda z: (z.numerator+z.denominator, z.denominator))
    separators = {}
    for z in rats:
        a,b = z.numerator,z.denominator
        v = -sp.Rational(a,b)
        if any(lo <= v <= hi for lo,hi in isol):
            continue
        band = sum(1 for lo,hi in isol if lo > v)
        if not 1 <= band < d or band in separators:
            continue
        weights = [(-1)**band*(-a)**i*b**(d-i) for i in range(d+1)]
        cleared = [[sum(c*w for c,w in zip(cs,weights)) for cs in mat] for mat in mats]
        if all(min(zs) >= 0 and zs[0] > 0 for zs in cleared):
            separators[band] = (str(v), min(map(min,cleared)))
        if len(separators) == d-1:
            break
    print("separator by # roots on right: (t, minimum signed cleared coefficient)",
          sorted(separators.items()), flush=True)
```
