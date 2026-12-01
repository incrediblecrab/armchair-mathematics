```python
from functools import cache
from math import comb, prod
from fractions import Fraction
import sympy as sp

y, t = sp.symbols("y t")  # y = m - 2

@cache
def S(n, b):
    if n < 0 or b < 0 or b > n:
        return 0
    if n == 0:
        return int(b == 0)
    return b*S(n-1, b) + S(n-1, b-1)

@cache
def transitions(n, k, b, m):
    # Number of flats with b nonzero blocks, by upper-interval mark count.
    counts = [0]*(b+1)
    for u in range(min(n-k, b)+1):
        ways = comb(n-k, u)*sum(
            (-1)**j*comb(n-k-u, j)*S(n-u-j, b-u-j)
            for j in range(n-k-u+1)
        )
        counts[b-u] += ways*m**(n-b)
    for z in range(1, n-b+1):
        choices = k if z == 1 else comb(n, z)
        counts[b] += choices*S(n-z, b)*m**(n-z-b)
    assert min(counts) >= 0
    return tuple((h, c) for h, c in enumerate(counts) if c)

@cache
def flags(n, k, mask, m):
    if not mask:
        return 1
    d = (mask & -mask).bit_length()
    return sum(c*flags(n-d, h, mask >> d, m)
               for h, c in transitions(n, k, n-d, m))

def gamma(r, k, m):
    size = 1 << (r-1)
    beta = [flags(r, k, mask, m) for mask in range(size)]
    for j in range(r-1):
        bit = 1 << j
        for mask in range(size):
            if bit & mask:
                beta[mask] -= beta[mask ^ bit]
    g = [0]*((r+1)//2)
    for s in range(size//2):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[(size-1) ^ s]
    assert g[0] == prod(1+i*m for i in range(r-1))*((r-1)*(m-1)+k)
    return g

def interpolate(vals):
    ans = sp.Poly(0, y, domain=sp.QQ)
    basis = sp.Poly(1, y, domain=sp.QQ)
    for j in range(len(vals)):
        ans += basis*vals[0]
        vals = [v-u for u, v in zip(vals, vals[1:])]
        basis = (basis*sp.Poly(y-j, y, domain=sp.QQ)).mul_ground(sp.Rational(1,j+1))
    return ans.set_domain(sp.ZZ)

def variations(seq):
    signs = [sp.sign(v) for v in seq if v]
    return sum(a != b for a,b in zip(signs, signs[1:]))

def sturm_at(row, offset):
    p = sp.Poly.from_list([a.eval(offset) for a in reversed(row)], t, domain=sp.QQ)
    q = p.sqf_part()
    seq = q.sturm()
    return (p.degree(), q.degree(),
            variations([(-1)**v.degree()*v.LC() for v in seq]),
            variations([v.eval(0) for v in seq]))

def critical(q):
    q = sp.Poly(q, y, domain=sp.ZZ)
    if q.eval(0) and all(c*q.eval(0) >= 0 for c in q.all_coeffs()):
        return []
    return [ab for ab, mult in q.intervals(inf=0, eps=sp.Rational(1,16))]

for r in (7, 9):
    d = (r-1)//2
    rows = []
    print("rank", r, flush=True)
    for k in range(1, r):
        vals = [gamma(r, k, m) for m in range(2, r+3)]
        row = [interpolate(list(v[:-1])) for v in zip(*vals)]
        assert [p.eval(r) for p in row] == vals[-1]
        rows.append(row)
        P = sp.Poly.from_list([p.as_expr() for p in reversed(row)], t, domain=sp.ZZ[y])
        prs = P.subresultants(P.diff())
        assert prs[-1].degree() == 0
        projections = (P.LC(), P.nth(0), prs[-1].LC())
        boxes = sorted(set(ab for q in projections for ab in critical(q)))
        offsets = {0}
        for a,b in boxes:
            offsets.update(range(max(0, int(sp.floor(a))-1), int(sp.ceiling(b))+2))
        tests = [(j+2, sturm_at(row, j)) for j in sorted(offsets)]
        print("k", k, "critical y boxes", boxes,
              "m:(deg,sqfdeg,V(-inf),V(0))", tests, flush=True)
        if k in (1, r-1):
            print("  G at m=2, ascending:", vals[0])

    affine = all(a-2*b+c == sp.Poly(0, y, domain=sp.ZZ)
                 for i in range(2, len(rows))
                 for a,b,c in zip(rows[i], rows[i-1], rows[i-2]))
    print("affine in k:", affine)
    # Seek simple rational separators uniform in both k and m. Certify the
    # sign by coefficients in y, not by inspecting sampled root locations.
    checkrows = [rows[0], rows[-1]] if affine else rows
    mats = [[[int(p.nth(j)) for p in row] for j in range(r)] for row in checkrows]
    base = sp.Poly.from_list([p.eval(0) for p in reversed(rows[0])], t)
    isol = [ab for ab, mult in base.intervals(eps=sp.Rational(1,100000))]
    brackets = {}
    rats = sorted({Fraction(a,b) for a in range(1,65) for b in range(1,129)},
                  key=lambda z: (z.numerator+z.denominator, z.denominator))
    for z in rats:
        a,b = z.numerator,z.denominator
        v = -sp.Rational(a,b)
        if any(lo <= v <= hi for lo,hi in isol):
            continue
        band = sum(lo > v for lo,hi in isol)
        if band not in range(1,d) or band in brackets:
            continue
        w = [(-1)**band*(-a)**i*b**(d-i) for i in range(d+1)]
        values = [[sum(c*f for c,f in zip(cs,w)) for cs in mat] for mat in mats]
        if all(min(zs) >= 0 and zs[0] > 0 for zs in values):
            brackets[band] = (str(v), min(map(min,values)))
        if len(brackets) == d-1:
            break
    print("separator by # roots on its right: (t, min signed cleared y coefficient)",
          sorted(brackets.items()), flush=True)
```
