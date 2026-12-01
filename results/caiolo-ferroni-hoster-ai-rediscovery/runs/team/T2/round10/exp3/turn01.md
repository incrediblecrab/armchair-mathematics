```python
from functools import cache
from itertools import product
from math import comb
import sympy as sp

q = sp.Symbol("q")
X = sp.Poly(q, q, domain=sp.ZZ)
one = X**0
zero = X - X

@cache
def gaussian(n, k, e):
    if k < 0 or k > n:
        return zero
    if k == 0 or k == n:
        return one
    return gaussian(n-1, k, e) + X**(e*(n-k))*gaussian(n-1, k-1, e)

@cache
def subcount(a, b, i, j, e):
    return gaussian(a, i, 1)*gaussian(b, j, e)

def recurrence(a, b, e, r, top):
    # At the unique truncation top, Prop. 4.7 cancels the last
    # monomial of each geometric sum in Prop. 4.6.
    h = [zero]*(r+1-int(top))
    for i in range(min(a, r-1)+1):
        for j in range(min(b, r-1-i)+1):
            d = r-i-j
            n = subcount(a, b, i, j, e)*(-1)**(d+1)
            for k, v in enumerate(aug(i, j, e)):
                nv = n*v
                for l in range(d+1-int(top)):
                    h[k+l] += nv
    return tuple(h)

@cache
def aug(i, j, e):
    return recurrence(i, j, e, i+j, False) if i+j else (one,)

def gamma_from_h(h):
    g = []
    rem = list(h)
    for k in range(4):
        c = rem[k]
        g.append(c)
        for t in range(7-2*k):
            rem[k+t] -= c*comb(6-2*k, t)
    assert all(v.is_zero for v in rem)
    return g

def flag_gamma(a, b, e):
    # Count flags upward using quotient spaces, independently of aug().
    @cache
    def flags(i, j, mask):
        if not mask:
            return one
        bit = mask & -mask
        r = bit.bit_length()
        return sum((subcount(a-i, b-j, u-i, r-u-j, e)
                    * flags(u, r-u, mask ^ bit)
                    for u in range(max(i, r-b), min(a, r-j)+1)), zero)
    beta = [flags(0, 0, m) for m in range(64)]
    full = beta[63]
    for k in range(6):
        for m in range(64):
            if m & (1 << k):
                beta[m] -= beta[m ^ (1 << k)]
    g = [zero]*4
    for s in range(32):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[63 ^ s]
    flags.cache_clear()
    return g, full

def discriminant(g):
    d, c, b, a = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

def profile(p):
    terms = p.terms()
    return (terms[-1][0][0], terms[0][0][0], len(terms),
            min(c for _, c in terms), p.LC())

def positive_axis(p):
    lo, hi, _, mn, _ = profile(p)
    if mn > 0:
        return [], [1]
    core = p.exquo(X**lo)
    roots = core.intervals(inf=0, eps=sp.Rational(1, 100000))
    samples = [(left+right)/2 for left, right in zip(
        [sp.S.Zero]+[iv[1] for iv, m in roots],
        [iv[0] for iv, m in roots]+[(roots[-1][0][1]+2) if roots else 2])]
    return roots, [sp.sign(core.eval(s)) for s in samples]

main = (5, 5, 2)
for a, b, e in [main]+[v for v in product((4,5,6),(4,5,6),(2,3)) if v != main]:
    h = recurrence(a, b, e, 7, True)
    g = gamma_from_h(h)
    independent, full = flag_gamma(a, b, e)
    assert independent == g
    D = discriminant(g)
    axis = positive_axis(D)
    print((a,b,e), "gamma degrees/LC", [(p.degree(), int(p.LC())) for p in g],
          "min nonzero gamma coeff", min(profile(p)[3] for p in g),
          "disc (valuation,degree,terms,min_nonzero,LC)", profile(D),
          "positive roots/multiplicities and interval signs", axis, flush=True)
    if (a,b,e) == main:
        for i,p in enumerate(g):
            v = profile(p)[0]
            print("g", i, "= q^", v, "* ascending",
                  [int(p.nth(k)) for k in range(v,p.degree()+1)])
        print("q=2 gamma", [p.eval(2) for p in g], "H", [p.eval(2) for p in h],
              "disc", D.eval(2))
        splits = []
        for i in range(1,6):
            j = 6-i
            f = subcount(a,b,i,j,e)*comb(6,i)
            for k in range(1,i+1):
                f *= gaussian(k,1,1)
            for k in range(1,j+1):
                f *= gaussian(k,1,e)
            splits.append(f)
            print("full flags split", (i,j), "degree/LC", (f.degree(),f.LC()))
        assert sum(splits,zero) == full
        print("full flags degree/LC", (full.degree(),full.LC()), flush=True)
```

