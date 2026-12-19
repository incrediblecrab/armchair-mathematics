```python
from functools import lru_cache
from fractions import Fraction
import sympy as sp

size, children = [], []
def branches(rem, first, stop):
    if not rem:
        yield ()
        return
    for i in range(first, stop):
        if size[i] > rem:
            break
        for tail in branches(rem-size[i], i, stop):
            yield (i,) + tail

for h in range(1, 12):
    stop = len(size)
    for ch in branches(h-1, 0, stop):
        size.append(h)
        children.append(ch)

pairs = [(735, 1415), (1738, 1896)]
def parents(i):
    out = []
    def visit(j, p):
        v = len(out)
        out.append(p)
        for c in children[j]:
            visit(c, v)
    visit(i, -1)
    return out

t = sp.symbols("t")
T = sp.Poly(t, t, domain=sp.ZZ)
@lru_cache(None)
def transformed(i):
    b, s = T**0, 0*T
    for j in children[i]:
        p, v, _ = transformed(j)
        s, b = s*p + b*v, b*p
    f = b-T*s
    return f+T*b, b, f

for i, j in pairs:
    _, b, f = transformed(i)
    _, c, g = transformed(j)
    factors = [p for p, _ in sp.gcd(f, g).factor_list()[1]
               if p.degree() > 1 and p.count_roots(0, 1)]
    assert len(factors) == 1
    m = factors[0]
    print("ports at vertex 0; parent lists:", i, parents(i), j, parents(j))
    print("common factor:", m.as_expr(), "t isolation:",
          m.intervals(inf=0, sup=1, eps=sp.Rational(1,1000)))
    r = (f.diff()*c - g.diff()*b).rem(m)
    assert not r.is_zero
    print("F1' B2 - F2' B1 modulo factor:", r.as_expr())

# Work only at odd numerators a over D. No determinant of a principal
# forest vanishes there, since a/D is nonintegral and its characteristic
# polynomial is monic integral. Inertia is therefore the count of negative
# scalar pivots in leaf-to-root elimination, with no singular-pivot rule.
D = 1 << 64
D2 = D*D
@lru_cache(None)
def cap(i, a):
    if i < 0:  # Star with k leaves, including a lone vertex when k=0.
        k = -1-i
        u = a*a-k*D2
        return u, a, int(u < 0)  # common positive factor suppressed
    v, s, neg = 1, 0, 0
    for j in children[i]:
        w, z, nj = cap(j, a)
        s, v = s*w + v*z, v*w
        neg += nj
    u = a*v-D2*s
    assert u and v
    return u, v, neg + ((u < 0) != (v < 0))

def gap_box(i, j, L, n):
    assert L >= 1
    @lru_cache(None)
    def above(m):
        a = 2*m+1
        u, v, neg = cap(i, a)
        for _ in range(L-1):
            w = a*u-D2*v
            assert w
            neg += (w < 0) != (u < 0)
            u, v = w, u
        w, z, nj = cap(j, a)
        whole = u*w-D2*v*z
        assert whole
        # The right root is eliminated last; replace its old pivot.
        return neg + nj - int((w < 0) != (z < 0)) + int(
            (whole < 0) != ((u < 0) != (z < 0)))
    def isolate(rank):
        lo, hi = 0, n*(D//2)
        assert above(lo) >= rank > above(hi)
        while hi-lo > 1:
            mid = (lo+hi)//2
            if above(mid) >= rank:
                lo = mid
            else:
                hi = mid
        return 2*lo+1
    a, b = isolate(1), isolate(2)
    assert [above(s//2) for s in (a, a+2, b, b+2)] == [1, 0, 2, 1]
    return a-b-2, a-b+2, a, b

records = [[], []]
print("n, certified best comet k, floor(1000 * certified lower gap ratio) for each pair:")
for n in range(26, 47):
    comets = {k: gap_box(-1-k, -1-k, n-2*k-1, n)
              for k in range((n-2)//2+1)}
    k = min(comets, key=lambda k: comets[k][1])
    c = comets[k]
    assert c[1] < min(v[0] for kk, v in comets.items() if kk != k)
    row = []
    for z, (i, j) in enumerate(pairs):
        L = n-size[i]-size[j]+1
        v = gap_box(i, j, L, n)
        lo, hi = Fraction(v[0], c[1]), Fraction(v[1], c[0])
        records[z].append((lo, hi, n, L, k, v, c))
        row.append((1000*lo).__floor__())
    print(n, k, *row)

for pair, rows in zip(pairs, records):
    lo, hi, n, L, k, v, c = min(rows, key=lambda r: r[0])
    print("pair", pair, "certified losses", sum(r[0] > 1 for r in rows),
          "certified wins", sum(r[1] < 1 for r in rows),
          "ratio strictly increasing:", all(r[1] < s[0] for r,s in zip(rows, rows[1:])))
    print("closest n,L,k:", n,L,k, "distinct closest:", all(hi < r[0] for r in rows if r[2] != n))
    print("scaled (gap_lo,gap_hi,lambda1_lo,lambda2_lo), eigenvalue bracket widths 2; D =",D)
    print("join:", v, "comet:", c, "ratio bounds:", lo, hi)
```
