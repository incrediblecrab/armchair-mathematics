```python
from collections import Counter
from functools import cache
from fractions import Fraction
from math import comb, factorial, gcd
import sympy as sp

n, m, s, t = sp.symbols("n m s t")

@cache
def ranks(mask):
    return tuple(i + 1 for i in range(mask.bit_length()) if mask >> i & 1)

@cache
def splits(mask, k, l):
    out = Counter()
    ds = ranks(mask)

    def visit(i, a, b, am, bm):
        if i == len(ds):
            out[am, bm] += 1
            return
        d = ds[i]
        for x in range(max(a, d-l), min(k, d-b) + 1):
            y = d-x
            visit(i+1, x, y,
                  am | (1 << (x-1) if 0 < x < k else 0),
                  bm | (1 << (y-1) if 0 < y < l else 0))
    visit(0, 0, 0, 0, 0)
    return tuple((a, b, v) for (a, b), v in out.items())

@cache
def uniform(N, mask):
    v, prev = 1, 0
    for d in ranks(mask):
        v *= comb(N-prev, d-prev)
        prev = d
    return v

@cache
def branch(k, l, pop, mask):
    return sum(v * uniform(pop+k, a) * uniform(pop+l, b)
               for a, b, v in splits(mask, k, l))

@cache
def flags(i, j, mask):
    return sum(v * branch(2, 4, i, a) * branch(3, 5, j, b)
               for a, b, v in splits(mask, 5, 6))

@cache
def gamma(r, i, j):
    d = r-1
    full = (1 << d)-1
    beta = [flags(i, j, z) for z in range(full+1)]
    for h in range(d):
        bit = 1 << h
        for z in range(full+1):
            if z & bit:
                beta[z] -= beta[z ^ bit]
    assert min(beta) >= 0
    g = [0]*5
    for z in range(1 << (d-1)):
        if not (z & (z << 1)):
            g[z.bit_count()] += beta[full ^ z]
    return tuple(g)

def interpolate(r):
    L = factorial(4)*factorial(6)
    fall = [list(reversed(sp.Poly(sp.prod(n-h for h in range(i)), n).all_coeffs()))
            for i in range(7)]
    ps = []
    for h in range(5):
        c = Counter()
        for i in range(5):
            for j in range(7):
                diff = sum((-1)**(i+j-a-b)*comb(i,a)*comb(j,b)*gamma(r,a,b)[h]
                           for a in range(i+1) for b in range(j+1))
                w = diff*(L//(factorial(i)*factorial(j)))
                for a, u in enumerate(fall[i]):
                    for b, v in enumerate(fall[j]):
                        c[a,b] += w*u*v
        ps.append(sp.Poly.from_dict(dict(c), (n,m), domain=sp.ZZ))
    g = gcd(L, *(int(p.content()) for p in ps))
    return L//g, [p.exquo_ground(g) for p in ps]

def on_ray(p, A, B, h, k):
    c = Counter()
    for (i,j), v in p.terms():
        c[h*i+k*j,] += v*A**i*B**j
    return sp.Poly.from_dict(dict(c), (s,), domain=sp.ZZ)

def variations(xs):
    signs = [1 if v > 0 else -1 for v in xs if v != 0]
    return sum(a != b for a,b in zip(signs, signs[1:]))

def sturm(g):
    p = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    q = p.sqf_part()
    seq = q.sturm()
    left = variations([(-1)**v.degree()*v.LC() for v in seq])
    right = variations([v.eval(0) for v in seq])
    return q.degree(), left, right, p.eval(0)

def stats(p):
    cs = p.coeffs()
    return (len(cs), sum(1 for c in cs if c < 0), min(cs))

def separator_certificate(ps):
    coeffs = [p.as_dict() for p in ps]
    support = sorted(set().union(*coeffs))
    rows = [tuple(int(c.get(z, 0)) for c in coeffs) for z in support]
    zero = support.index((0,0))
    tested = sorted({Fraction(a,b) for a in range(1,81) for b in range(1,81)
                     if a+b <= 81} | {Fraction(1,2**i) for i in range(7,15)})
    good = {1: [], -1: []}
    for v in tested:
        a, b = v.numerator, v.denominator
        weights = [(-a)**h*b**(4-h) for h in range(5)]
        vals = [sum(x*y for x,y in zip(row,weights)) for row in rows]
        for sign in (-1, 1):
            if sign*vals[zero] > 0 and all(sign*x >= 0 for x in vals):
                good[sign].append((v, min(sign*x for x in vals if x)))
    height = lambda z: z[0].numerator+z[0].denominator
    best = None
    for middle in good[1]:
        left = [z for z in good[-1] if z[0] < middle[0]]
        right = [z for z in good[-1] if z[0] > middle[0]]
        if left and right:
            triple = (min(left,key=height), middle, min(right,key=height))
            score = sum(map(height,triple))
            if best is None or score < best[0]:
                best = (score, triple)
    return None if best is None else [(str(-v),margin) for v,margin in best[1]]

paths = [(1,1,1,1), (1,4,1,1), (4,1,1,1), (1,1,1,2), (1,1,2,1)]
for r in (9,10):
    den, ps = interpolate(r)
    off = gamma(r,7,11)
    assert [p.eval({n:7,m:11}) for p in ps] == [den*v for v in off]
    e,d,c,b,a = ps
    I = 12*a*e - 3*b*d + c**2
    J = 72*a*c*e + 9*b*c*d - 27*a*d**2 - 27*b**2*e - 2*c**3
    disc = (4*I**3 - J**2).exquo_ground(27)
    base = gamma(r,0,0)
    D0 = sp.discriminant(sum(v*t**h for h,v in enumerate(base)), t)
    assert disc.eval({n:0,m:0}) == den**6*D0
    print("RANK",r,"gamma(0,0)",base,"disc(0,0)",D0,"gamma(7,11)",off,flush=True)
    print("common denominator",den,"bidegrees",[p.degree_list() for p in ps])
    print("monomial stats (#nonzero,#negative,min) for constant, leading, discriminant:",
          [stats(p) for p in (e,a,disc)])
    print("full-quadrant separators and minimum nonzero signed numerator coefficients:",
          separator_certificate(ps),flush=True)
    for path in paths:
        A,B,h,k = path
        bad = sp.Poly(1,s,domain=sp.ZZ)
        info = []
        for P in (disc,a,e):
            f = on_ray(P,*path)
            assert not f.is_zero, ("persistent factor or degree drop",r,path)
            V = variations(f.all_coeffs())
            info.append((f.degree(),V))
            if V or f.eval(0) == 0:
                bad *= f.primitive()[1]
        isolated = (bad.intervals(inf=0,eps=sp.Rational(1,8))
                    if bad.degree() else [])
        samples = {0,1}
        for (lo,hi),mult in isolated:
            samples.update(range(max(0,int(sp.floor(lo))-1),int(sp.floor(hi))+3))
        tests = []
        for z in sorted(samples):
            i,j = A*z**h,B*z**k
            g = [p.eval({n:i,m:j})/den for p in ps]
            deg,L,R,g0 = sturm(g)
            tests.append((z,deg,L,R))
            if L-R != deg or g0 <= 0:
                print("CANDIDATE",r,i,j,g,flush=True)
        print("ray",path,"(degree,Descartes variations) for D,lead,const",info,
              "nonnegative exceptional intervals",isolated,
              "Sturm (s,sqf degree,V(-inf),V(0))",tests,flush=True)
```
