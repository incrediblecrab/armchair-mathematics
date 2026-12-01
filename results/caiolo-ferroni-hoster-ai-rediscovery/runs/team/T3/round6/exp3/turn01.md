```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, factorial, prod
import sympy as S

t, u = S.symbols("t u")  # u = m - 2

@cache
def parts(n, low=1):
    if n == 0:
        return ((),)
    return tuple((a,) + p for a in range(low, n + 1)
                 for p in parts(n - a, a))

@cache
def labeled(p):
    return factorial(sum(p)) // (
        prod(factorial(b) for b in p) *
        prod(factorial(c) for c in Counter(p).values()))

@cache
def splits(p):
    if not p:
        return {(): 1}
    out = Counter()
    for a, n in splits(p[1:]).items():
        for b in parts(p[0]):
            v = tuple(sorted(a + tuple(i for i in b if i > 1)))
            out[v] += n * labeled(b)
    return out

def rank(z, p):
    return z + sum(b - 1 for b in p)

@cache
def proper(z, p):
    R = rank(z, p)
    out = Counter()
    for w in range(z + 1):
        s = z - w
        for b in parts(s):
            e = s - len(b)
            c = comb(z, w) * labeled(b)
            new = tuple(i for i in b if i > 1)
            for a, n in splits(p).items():
                q = tuple(sorted(a + new))
                d = R - rank(w, q)
                if d:
                    out[w, q, d, e] += c * n
                else:
                    assert (w, q, e, c*n) == (z, p, 0, 1)
    return tuple((*key, n) for key, n in out.items())

@cache
def FH(full, m, z, p):
    R = rank(z, p)
    if not R:
        return (1,), (1,)
    bins = [[0] * (R - d + 1) for d in range(R + 1)]
    for w, q, d, e, n in proper(z, p):
        if not full and w == 1:
            continue
        f = FH(full, m, w, q)[0]
        scale = (-1)**(d + 1) * n * m**e
        for i, v in enumerate(f):
            bins[d][i] += scale * v
    h, tail = [0]*R, [0]*(R+1)
    for d in range(1, R + 1):
        for i, v in enumerate(bins[d]):
            for j in range(d):
                h[i+j] += v
            tail[i+d] += v
    f = [a+b for a, b in zip(h+[0], tail)]
    assert h == h[::-1] and f == f[::-1]
    return tuple(f), tuple(h)

def check_chi(full, m, r):
    actual = [(-1)**r * FH(full, m, r, ())[0][0]] + [0]*r
    for w, q, d, e, n in proper(r, ()):
        if full or w != 1:
            actual[d] += n*m**e * (-1)**(r-d) * FH(full, m, w, q)[0][0]
    expected = [1]
    for root in [1+i*m for i in range(r-1)] + [(r-1)*(m-1)+r*full]:
        old = expected
        expected = [0]+old
        for i, a in enumerate(old):
            expected[i] -= root*a
    assert actual == expected

def gamma(h):
    d = len(h)-1
    rem = list(h)
    g = []
    for j in range(d//2 + 1):
        a = rem[j]
        g.append(a)
        for i in range(d-2*j+1):
            rem[i+j] -= a*comb(d-2*j, i)
    assert not any(rem)
    return g

def interpolate(vals):
    layer, newton = list(vals), []
    for i in range(len(vals)):
        a, rem = divmod(layer[0], factorial(i))
        assert not rem
        newton.append(a)
        layer = [v-w for w, v in zip(layer, layer[1:])]
    p = []
    for i in reversed(range(len(newton))):
        old = p
        p = [newton[i]] + old
        for j, a in enumerate(old):
            p[j] -= i*a
    return p

def ev(p, v):
    out = 0
    for a in reversed(p):
        out = out*v+a
    return out

def poly(p, gen):
    return S.Poly.from_list(list(reversed(p)), gen, domain=S.ZZ)

def variations(seq):
    signs = [1 if a > 0 else -1 for a in seq if a]
    return sum(a != b for a,b in zip(signs, signs[1:]))

def sturm_pair(p):
    chain = poly(p, t).to_field().sturm()
    return (variations([f.LC()*(-1)**f.degree() for f in chain]),
            variations([f.TC() for f in chain]))

def exceptions(p):
    if p[0] > 0 and min(p) >= 0:
        return []
    return poly(p, u).intervals(inf=0, eps=S.Rational(1, 4))

def separators(ends, r):
    g = (r-1)//2
    rows = [list(row) for end in ends for row in zip(*end)]
    candidates = sorted({Fraction(a,b) for a in range(1,21) for b in range(1,257)})
    good = {}
    for c in candidates:
        a, b = c.numerator, c.denominator
        weights = [(-a)**j*b**(g-j) for j in range(g+1)]
        vals = [sum(v*w for v,w in zip(row, weights)) for row in rows]
        for s in (-1,1):
            if min(s*v for v in vals) >= 0 and all(s*vals[i] > 0 for i in (0,r)):
                good[c] = s
                break
    for height in sorted({c.numerator+c.denominator for c in good}):
        pts = []
        for c in candidates:
            if c.numerator+c.denominator <= height and good.get(c) == (-1)**(len(pts)+1):
                pts.append(c)
                if len(pts) == g-1:
                    return [str(-v) for v in pts]
    return None

for r in range(7, 13):
    g = (r-1)//2
    ends = []
    for full in (0, 1):
        samples = []
        for m in range(2, r+3):
            samples.append(gamma(FH(full, m, r, ())[1]))
            check_chi(full, m, r)
        a = [interpolate(col) for col in zip(*samples[:-1])]
        assert [ev(p, r) for p in a] == samples[-1]
        ends.append(a)
    A, B = ends
    delta = [[(b-a)//r for a,b in zip(P,Q)] for P,Q in zip(A,B)]
    assert all(r*d == b-a for P,Q,D in zip(A,B,delta) for a,b,d in zip(P,Q,D))
    D = (2*g-2)*(r-1)
    sturms, exc = set(), []
    min_disc = min_disc_coeff = min_lc_coeff = None
    for k in range(r+1):
        P = [[a+k*d for a,d in zip(v,w)] for v,w in zip(A,delta)]
        for label, p in (("constant", P[0]), ("leading", P[-1])):
            bad = exceptions(p)
            if bad:
                exc.append((k,label,str(bad)))
        lc = min(P[-1])
        min_lc_coeff = lc if min_lc_coeff is None else min(lc,min_lc_coeff)
        discs = []
        for j in range(D+2):
            co = [ev(p,j) for p in P]
            assert co[-1] != 0
            discs.append(int(poly(co,t).discriminant()))
        dp = interpolate(discs[:-1])
        assert ev(dp,D+1) == discs[-1]
        bad = exceptions(dp)
        if bad:
            exc.append((k,"disc",str(bad)))
        val = (discs[0],k)
        min_disc = val if min_disc is None else min(min_disc,val)
        min_disc_coeff = min(dp) if min_disc_coeff is None else min(min_disc_coeff,min(dp))
        at2 = [p[0] for p in P]
        pair = sturm_pair(at2)
        sturms.add(pair)
        if pair[0]-pair[1] != g:
            print("inspect m=2:", r,k,at2,pair, flush=True)
        if (r,k) == (7,3):
            h = [sum(a*comb(r-1-2*j,i-j) for j,a in enumerate(at2)
                     if 0 <= i-j <= r-1-2*j) for i in range(r)]
            print("example (r,m,k)=(7,2,3), ascending gamma,H:",at2,h,flush=True)
    print("r",r,"Sturm(-inf,0)",sturms,"exceptions u>=0",exc,
          "min disc(m=2),k",min_disc,"min shifted disc coeff",min_disc_coeff,
          "min shifted leading coeff",min_lc_coeff,
          "uniform endpoint separators",separators(ends,r),flush=True)
```
