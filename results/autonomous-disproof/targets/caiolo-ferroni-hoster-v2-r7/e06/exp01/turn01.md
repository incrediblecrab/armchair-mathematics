```python
from functools import cache
from itertools import accumulate
from fractions import Fraction
from math import comb, frexp
from collections import Counter
import numpy as np
import sympy as sp

@cache
def ga(z, a, b):
    if not 0 <= b <= a:
        return 0
    if b == 0:
        return 1
    return ga(z, a, b-1) * (z**(a-b+1)-1) // (z**b-1)

@cache
def T(q, d, u, v):
    if not v <= u <= d*v:
        return 0
    a = ga(q, d*v, u) - sum(ga(q**d, v, j)*T(q, d, u, j)
                              for j in range((u+d-1)//d, v))
    assert a > 0
    return a

@cache
def tails(q, d, b, u):
    # Entry v counts u-spaces with K-span dimension at least v.
    a = [0]*(min(b, u)+2)
    for v in range(len(a)-2, -1, -1):
        a[v] = a[v+1] + ga(q**d, b, v)*T(q, d, u, v)
    assert a[0] == ga(q, d*b, u)
    return a

def solve(r, rows):
    # For rank gap e, F=A^{-1} uses -A_e; H=FB uses B_e-A_e.
    # These are signed sums of consecutive powers through e and e-1.
    start, end = [0]*(r+1), [0]*(r+1)
    for count, f in rows:
        e = r-(len(f)-1)
        assert e > 0
        weight = count if e % 2 else -count
        for j, c in enumerate(f):
            v = weight*c
            start[j] += v
            end[j+e] += v
    f = tuple(accumulate(a-b for a, b in zip(start, [0]+end)))
    h = tuple(accumulate(a-b for a, b in zip(start, end)))
    assert h[-1] == 0 and h[:-1] == h[:-1][::-1] and f == f[::-1]
    return f, h[:-1]

@cache
def ordinary(q, u):
    if u == 0:
        return (1,)
    return solve(u, ((ga(q, u, j), ordinary(q, j)) for j in range(u)))[0]

@cache
def mixed(q, d, b, k):
    r = b+k
    assert (d-1)*b >= k
    rows = []
    for u in range(r):
        a = tails(q, d, b, u)
        vmin = max(0, u-k+1)
        if vmin < len(a) and a[vmin]:
            rows.append((a[vmin], ordinary(q, u)))
    for j in range((k+d-2)//(d-1), b):
        rows.append((ga(q**d, b, j), mixed(q, d, j, k)[0]))
    return solve(r, rows)

def gamma(q, d, n, k):
    h = list(mixed(q, d, n, k)[1])
    s = len(h)-1
    g = []
    for i in range(s//2+1):
        c = h[i]
        g.append(c)
        for j in range(s-2*i+1):
            h[i+j] -= c*comb(s-2*i, j)
    assert not any(h) and min(g) > 0
    return g

def sign_at_minus(g, a):
    p, b = a.numerator, a.denominator
    h, power = g[-1], 1
    for c in g[-2::-1]:
        power *= b
        h = -p*h + power*c
    return (h > 0)-(h < 0)

def separators(g):
    # Floating point only proposes separators; all acceptance tests are integer signs.
    m = len(g)-1
    s = round((g[0].bit_length()-g[-1].bit_length())/m)
    a = [c << (s*i-min(0, s*m)) for i, c in enumerate(g)]
    mx = max(a)
    z = np.roots([c/mx for c in reversed(a)])
    roots = sorted(float(-w.real)*2.0**s for w in z)
    points = []
    for i, (l, h) in enumerate(zip(roots, roots[1:]), 1):
        if not 0 < l < h:
            return None
        mid = (l+h)/2
        f, e = frexp(mid)
        for prec in (5, 15, 52):
            a = Fraction(round(f*2**prec), 1) * Fraction(2)**(e-prec)
            if (not points or a > points[-1]) and sign_at_minus(g, a) == (-1)**i:
                points.append(a)
                break
        else:
            return None
    return points

def sturm(g):
    t = sp.Symbol('t')
    p = sp.Poly.from_list(g[::-1], t, domain=sp.ZZ)
    sq = p.sqf_part()
    chain = sq.to_field().sturm()
    def variations(values):
        signs = [sp.sign(v) for v in values if v != 0]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    left = variations([f.LC()*(-1)**f.degree() for f in chain])
    right = variations([f.eval(0) for f in chain])
    return sq.degree(), left, right, left-right

anchor = (2, 3, 6, 3)
g = gamma(*anchor)
print("anchor (q,d,n,k)", anchor, "gamma ascending", g,
      "Sturm (sqf degree,V(-inf),V(0),count)", sturm(g),
      "separator magnitudes", [str(a) for a in separators(g) or []], flush=True)

total = Counter()
misses = []
worst = None
for q in (2, 3, 5):
    for d in range(2, 9):
        counts = Counter()
        for r in range(9, 31):
            for k in range(1, r):
                n = r-k
                if k >= (d-1)*n:
                    continue
                params = (q, d, n, k)
                g = gamma(*params)
                m = len(g)-1
                counts["cases"] += 1
                ratio, i = min((1000*g[i]**2//(g[i-1]*g[i+1]), i)
                               for i in range(1, m))
                if worst is None or ratio < worst[0]:
                    worst = ratio, params, i
                if all(g[i]**2 > 4*g[i-1]*g[i+1] for i in range(1, m)):
                    counts["factor_four"] += 1
                pts = separators(g)
                if pts is not None:
                    counts["certified_by_signs"] += 1
                    counts["distinct_negative_gamma_roots"] += m
                else:
                    misses.append(params)
                    counts["needs_exact_isolation"] += 1
        print("field", (q, d), dict(counts), flush=True)
        total.update(counts)
        mixed.cache_clear()
        tails.cache_clear()
        T.cache_clear()
print("TOTAL", dict(total), "minimum floor(1000*g_i^2/(g_{i-1}g_{i+1})), parameters, i:", worst)
print("unresolved:", len(misses), misses[:40], flush=True)
if misses:
    p = misses[0]
    g = gamma(*p)
    print("first unresolved", p, "Sturm", sturm(g), "gamma", g, flush=True)
```
