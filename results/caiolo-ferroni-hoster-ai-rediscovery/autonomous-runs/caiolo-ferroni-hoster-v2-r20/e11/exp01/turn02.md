```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import comb
import sympy as sp

x = sp.symbols("x")

@cache
def parts(n, least=1):
    if n == 0:
        return ((),)
    return tuple((i,) + b for i in range(least, n+1)
                 for b in parts(n-i, i))

@cache
def subbranches(b):
    # Number of labelled private subsets with each resulting branch partition.
    if not b:
        return {(): 1}
    out = Counter()
    for a, w in subbranches(b[:-1]).items():
        out[a] += w
        for i in range(1, b[-1]+1):
            t = tuple(sorted(a + (i,)))
            out[t] += w * comb(b[-1], i)
    assert sum(out.values()) == 1 << sum(b)
    return dict(out)

@cache
def rankN(c, b):
    return min(3 if len(b) >= 2 else 2, int(c != 0) + sum(b))

@cache
def core(c, b):
    # Strip coloops of the restriction: their duals are loops, in every flat.
    r = rankN(c, b)
    if c and rankN(c-1, b) < r:
        return core(c-1, b)
    for i, v in enumerate(b):
        if i and v == b[i-1]:
            continue
        a = b[:i] + ((v-1,) if v > 1 else ()) + b[i+1:]
        if rankN(c, a) < r:
            return core(c, a)
    return c, b

@cache
def hstar(c, b):
    if (c, b) != core(c, b):
        return hstar(*core(c, b))
    r = c + sum(b) - rankN(c, b)
    if not r:
        assert (c, b) == (0, ())
        return (1,)
    # L H* = Z, where L(d)=(-1)^d(1+...+x^d), Z(d)=(-x)^d.
    # An upper flat corresponds to a cyclic subset T; its corank is nullity(T).
    diff = [0] * (r+2)
    for a, w in subbranches(b).items():
        for j in range(c+1):
            if (j,a) == (c,b) or core(j,a) != (j,a):
                continue
            d = r - (j + sum(a) - rankN(j,a))
            assert d > 0
            scale = (-1)**(d+1) * comb(c,j) * w
            for k, v in enumerate(hstar(j,a)):
                z = scale*v
                diff[k] += z
                diff[k+d+1] -= z
    h = list(accumulate(diff))[:r+1]
    h[r] += (-1)**r
    assert h.pop() == 0 and h == h[::-1] and h[0] > 0
    return tuple(h)

def gamma(h):
    D = len(h)-1
    g = []
    for k in range(D//2+1):
        g.append(h[k]-sum(v*comb(D-2*i,k-i) for i,v in enumerate(g)))
    return tuple(g)

candidate = (44,130555,13011643,251045560,1540536354,3671361606)
assert hstar(9,(3,3)) == candidate + candidate[::-1]

@cache
def certify(g):
    p = sp.Poly.from_list(g[::-1], x, domain=sp.ZZ)
    intervals = p.intervals(eps=sp.Rational(1,10**11))
    if not (len(intervals) == p.degree() and
            all(mult == 1 and hi < 0 for (lo,hi),mult in intervals)):
        return None
    # Rigorous enclosure of min_i |z_i|/|z_{i+1}|, z_1 < ... < z_d < 0.
    I = [pair for pair,_ in intervals]
    return (min(b/c for (a,b),(c,d) in zip(I,I[1:])),
            min(a/d for (a,b),(c,d) in zip(I,I[1:])))

def scaled_bounds(pair):
    return (int(sp.floor(10**8*pair[0])), int(sp.ceiling(10**8*pair[1])))

samples = []
fail = []
mins = [None]*6
seps = (0,sp.Rational(-1,400),sp.Rational(-1,30),sp.Rational(-1,6),-1)
for m in range(1,14):
    for b in parts(15-m):
        if len(b) < 2:
            continue
        h = hstar(m,b)
        assert len(h) == 12
        g = gamma(h)
        gap = certify(g)
        if gap is None:
            fail.append((m,b,h,g))
            continue
        samples.append((gap,m,b,g))
        vals = [(-1)**i * sum(v*t**k for k,v in enumerate(g))
                for i,t in enumerate(seps)] + [g[-1]]
        mins = [v if a is None else min(a,v) for a,v in zip(mins,vals)]

print("pass, fail, distinct gamma polynomials:", len(samples),len(fail),
      len({u[3] for u in samples}))
print("failures:",fail[:3])
print("minimum sign-corrected evaluations at",seps,"then leading coefficient:",mins)
samples.sort(key=lambda u:u[0][1])
print("closest cases (m, branches, 1e8 * gap enclosure):")
for gap,m,b,g in samples[:10]:
    print(m,b,scaled_bounds(gap))
if samples:
    gap,m,b,g = samples[0]
    print("closest gamma:",g)
    print("strictly beats every different gamma:",
          all(gap[1] < t[0][0] for t in samples if t[3] != g))
    print("closest at each m:")
    for m in range(1,14):
        s = next(t for t in samples if t[1]==m)
        print(m,s[2],scaled_bounds(s[0]))
```
