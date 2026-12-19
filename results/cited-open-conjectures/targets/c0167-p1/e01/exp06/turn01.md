```python
from collections import Counter
from math import isqrt
import sympy as S

t = S.symbols("t")
F = S.Rational

# Order: X0,X1,X2,X3, U ordinary,U endpoint, B1,B2,B3, Z endpoint,Z ordinary.
def pattern(switched):
    C = S.zeros(11)
    for group in (range(4), range(4, 9), range(9, 11)):
        for i in group:
            for j in group:
                C[i, j] = 1
    for i in range(4):
        for j in range(4, 9):
            joined = j < 6 or ((i in (0, j-5)) != switched)
            C[i, j] = C[j, i] = int(joined)
    C[5, 9] = C[9, 5] = 1
    return C

C = [pattern(False), pattern(True)]
def quotient(c, sizes):
    return c * S.diag(*sizes) - S.eye(len(sizes))

def poly(q):
    return q.charpoly(t).as_poly()

# Exact inertia via Descartes: all quotient eigenvalues are real.
def variations(cs):
    signs = [S.sign(v) for v in cs if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def inertia(p, x):
    q = p.shift(x)
    pos = variations(q.all_coeffs())
    neg = variations([a*(-1)**k[0] for k, a in q.terms()])
    return (pos, neg, p.degree()-pos-neg)

# A size-independent test: for x <= -1 the symmetric quotient minus xI
# is congruent to C + (-1-x) diag(1/n_i), which is <= C + (-1-x) I.
# Thus every lower-tail eigenvalue count at x for the unit-cell seed
# persists under every allowed enlargement, even when the sizes differ.
for k, c in enumerate(C):
    p = poly(c-S.eye(11))
    print("unit-cell seed", k, "charpoly:", S.factor(p.as_expr()))
    counts = {}
    for x in (-2, -F(8,5)):
        a = inertia(p, x)
        counts[x] = a[1]+a[2]
        print("  shift", x, "(positive,negative,zero)", a)
    h, j = counts[-2], counts[-F(8,5)]
    weight = 4*h + F(64,25)*(j-h)
    print("  lower bound on sum of negative quotient eigenvalue squares:", weight,
          "; needed in addition to n-11 omitted modes:", 10)

def terms(q, sizes):
    d = list(map(int, q*S.ones(q.rows, 1)))
    out = Counter()
    for i in range(q.rows):
        for j in range(i, q.rows):
            e = int(sizes[i]*q[i,j]) // (2 if i == j else 1)
            if e:
                out[d[i]*d[j]] += e
    return sorted(out.items())

def r_bounds(terms_, scale=10**55):
    lo = hi = 0
    for d, e in terms_:
        a = isqrt((scale*e)**2 // d)
        lo += a
        hi += a + int(a*a*d != (scale*e)**2)
    return F(lo,scale), F(hi,scale)

def root_bounds(p):
    roots = []
    for (a,b), mult in p.intervals(eps=F(1,10**24)):
        roots.extend([(a,b)]*mult)
    return roots

def enclosure(lo, hi, scale=10**15):
    return (int(S.floor(lo*scale)), int(S.ceiling(hi*scale)), scale)

for s,u,b1,b2,b3 in [(1,2,1,1,1),(1,20,1,1,1),(1,200,1,1,1),
                       (1,2000,1,1,1),(1,2,1,1,100),(1,2,100,100,100),
                       (10,2,2,5,50),(20,100,1,3,7)]:
    left = [s]*4+[u-1,1,b1,b2,b3]
    rho = root_bounds(poly(quotient(C[0][:9,:9],left)))[-1]
    z0 = int(S.floor(rho[0]+1))
    records = []
    for z in range(max(3,z0-1),z0+3):
        n = left+[1,z-1]
        qs = [quotient(c,n) for c in C]
        p = poly(qs[0])
        assert p == poly(qs[1])
        lam = root_bounds(p)[-2]
        assert lam[0] > -1
        ts = [terms(q,n) for q in qs]
        rr = [r_bounds(v) for v in ts]
        k = int(rr[1][1] < rr[0][0])
        assert rr[k][1] < rr[1-k][0] or ts[0] == ts[1]
        gap = rr[k][0]-1-lam[1], rr[k][1]-1-lam[0]
        drop = rr[1-k][0]-rr[k][1], rr[1-k][1]-rr[k][0]
        records.append((gap[1], z, k, gap, drop, ts[k], p, rr[k], lam))
    _,z,k,gap,drop,ts,p,r,lam = min(records, key=lambda a:a[0])
    print("tuple (s,u,b1,b2,b3,z)", (s,u,b1,b2,b3,z), "lower orientation", k,
          "gap [a,b]/q", enclosure(*gap), "switch difference [a,b]/q", enclosure(*drop))
    if (s,u,b1,b2,b3) == (1,2,1,1,1):
        x = F(S.floor((lam[1]+r[0]-1)*5000),10000)
        print("  exact lower R = sum e/sqrt(d) for (d,e):", ts)
        print("  separator", x, "inertia", inertia(p,x),
              "lambda2 < x < R-1:", lam[1] < x < r[0]-1)
```
