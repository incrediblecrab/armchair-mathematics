```python
from collections import Counter
from functools import cache
from math import comb, factorial
import sympy as sp

NMAX = 24
z = sp.Symbol("z")
# Each coefficient is at most 2^n times the number of maximal flat chains,
# which is at most n! by the minimum-element cover labeling.
B = 1 << ((factorial(NMAX) << NMAX).bit_length() + 1)
R = [(-B)**j for j in range(NMAX + 1)]
Q = [(-1)**j * (B**(j+1) - 1) // (B - 1) for j in range(NMAX + 1)]

def canon(p):
    return tuple(sorted((v for v in p if v), reverse=True))

@cache
def rank(a, p):
    return min(int(a > 0) + sum(p), 1 + min(2, len(p)))

@cache
def core(a, p):
    # The complement of a dual flat has no coloops in its restriction.
    r = rank(a, p)
    if a and rank(a-1, p) < r:
        return core(a-1, p)
    for i, b in enumerate(p):
        if i and p[i-1] == b:
            continue
        t = canon(p[:i] + (b-1,) + p[i+1:])
        if rank(a, t) < r:
            return core(a, t)
    return a, p

@cache
def subshapes(p):
    # Count labeled peripheral subsets, merging equal sorted profiles.
    if not p:
        return {(): 1}
    b = p[-1]
    out = Counter()
    for t, w in subshapes(p[:-1]).items():
        for j in range(b+1):
            out[canon(t + (j,))] += w * comb(b, j)
    return dict(out)

def nullity(a, p):
    return a + sum(p) - rank(a, p)

@cache
def H(a, p):
    # H^*_{E\Y,E}(B), where Y has cyclic profile (a,p).
    d = nullity(a, p)
    if not d:
        assert (a, p) == (0, ())
        return 1
    sums = [0] * (d+1)
    for t, w in subshapes(p).items():
        for c in range(a+1):
            if (c, t) == (a, p) or core(c, t) != (c, t):
                continue
            j = d - nullity(c, t)
            assert j > 0
            sums[j] += comb(a, c) * w * H(c, t)
    return R[d] - sum(Q[j] * sums[j] for j in range(1, d+1))

@cache
def gamma(a, p):
    c, t = core(a, p)
    d = nullity(c, t) - 1
    assert d >= 0
    v = H(c, t)
    h = []
    for _ in range(d+1):
        v, digit = divmod(v, B)
        h.append(digit)
    assert v == 0 and h == h[::-1]
    m = sum(t)
    independent = [1, c+m, c*m + comb(m, 2),
                   c*(comb(m, 2) - sum(comb(b, 2) for b in t))
                   + comb(m, 3) - sum(comb(b, 3) for b in t)]
    r = rank(c, t)
    assert h[0] == sum((-1)**(r-i)*independent[i] for i in range(r+1))
    g = []
    for i in range(d//2 + 1):
        u = h[i]
        g.append(u)
        for k in range(d-2*i+1):
            h[i+k] -= u * comb(d-2*i, k)
    assert not any(h) and min(g) >= 0 and g[0] > 0
    while g[-1] == 0:
        g.pop()
    return tuple(g)

def polynomial(g):
    return sp.Poly.from_list(list(reversed(g)), z, domain=sp.ZZ)

def variations(signs):
    s = [v for v in signs if v]
    return sum(a != b for a, b in zip(s, s[1:]))

@cache
def sturm(g):
    f = polynomial(g).sqf_part()
    chain = [f]
    if f.degree():
        chain.append(f.diff().primitive()[1])
    while chain[-1].degree() > 0:
        u, v = chain[-2:]
        w = u.prem(v)
        assert not w.is_zero
        power = u.degree() - v.degree() + 1
        if v.LC() > 0 or power % 2 == 0:
            w = -w
        chain.append(w.primitive()[1])
    signs = lambda xs: tuple(int(sp.sign(x)) for x in xs)
    neg = signs(u.LC()*(-1)**u.degree() for u in chain)
    zero = signs(u.TC() for u in chain)
    pos = signs(u.LC() for u in chain)
    return (f.degree(), variations(neg), variations(zero), variations(pos)), (neg, zero, pos)

seen = {}
def test(a, p):
    p = canon(p)
    key = a, p
    if key not in seen:
        g = gamma(a, p)
        (e, vn, vz, vp), signs = sturm(g)
        if vn-vz != e:
            print("COUNTEREXAMPLE (a,petals):", key, "rank M:", nullity(a,p),
                  "gamma ascending:", g, "square-free degree:", e,
                  "Sturm signs at -inf,0,+inf:", signs,
                  "variations:", (vn,vz,vp), flush=True)
            raise SystemExit
        seen[key] = g
    return seen[key]

g = test(9, (3,3))
assert g[0] == 44
print("Seed (9;3,3): gamma ascending =", g, "Sturm =", sturm(g), flush=True)

target = set()
for a in range(1,12):
    for tail in ((3,), (2,1), (1,1,1)):
        p = canon((12-a,) + tail)
        g = test(a,p)
        target.add((a,p))
        if a in (1,9,11):
            print("target", (a,p), g, "Sturm(deg,V-,V0,V+) =", sturm(g)[0])
print("15-element designated profiles passed:", len(target), flush=True)

def partitions(n, cap, slots):
    if n == 0:
        yield ()
    elif slots:
        for b in range(min(n, cap), 0, -1):
            for rest in partitions(n-b, b, slots-1):
                yield (b,) + rest

for n in range(6, NMAX+1):
    for a in range(1,n-1):
        for p in partitions(n-a, n-a, n if n <= 20 else 3):
            if len(p) >= 2:
                test(a,p)
    rows = [g for (a,p),g in seen.items() if a+sum(p) == n]
    print("n =", n, "profiles =", len(rows),
          "distinct negative gamma root counts =", dict(Counter(sturm(g)[0][0] for g in rows)),
          "nonsquarefree =", sum(sturm(g)[0][0] != len(g)-1 for g in rows), flush=True)

# Look for a single short sign certificate for the proposed 15-element profiles.
intervals = []
for key in sorted(target):
    g = seen[key]
    roots = polynomial(g).intervals(eps=sp.Rational(1, 10**7))
    if len(roots) == 5 and all(mult == 1 for _, mult in roots):
        intervals.append([ab for ab, _ in roots])
if len(intervals) == len(target):
    cuts = []
    for j in range(4):
        lo = max(row[j][1] for row in intervals)
        hi = min(row[j+1][0] for row in intervals)
        if lo >= hi:
            break
        for den in range(1,10001):
            cut = sp.Rational(sp.floor(lo*den)+1, den)
            if cut < hi:
                cuts.append(cut)
                break
    if len(cuts) == 4:
        fs = [polynomial(seen[key]) for key in target]
        patterns = {tuple(sp.sign(f.eval(s)) for s in cuts+[0]) for f in fs}
        print("Common rational cuts (increasing):", cuts, "signs at cuts then zero:", patterns)
print("Total distinct parameter profiles passed:", len(seen), flush=True)
```
