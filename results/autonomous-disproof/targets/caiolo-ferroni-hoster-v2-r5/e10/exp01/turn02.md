```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb, prod
import sympy as sp

t = sp.Symbol("t")

def rank(kind, lengths):
    return int(kind == "theta") + sum(l - 1 for l in lengths)

@cache
def augmented(kind, lengths):
    # F* = B^{-1} on the graphic lattice; contract each flat and simplify.
    r = rank(kind, lengths)
    if r == 0:
        return (1,)
    minors = Counter()
    if kind == "theta":
        # Distinct terminals: each path retains at least one edge.
        for h in product(*(range(1, l + 1) for l in lengths)):
            if h == lengths:
                continue
            q = ((1,) if 1 in h else ()) + tuple(sorted(x for x in h if x > 1))
            minors["theta", q] += prod(comb(l, x) for l, x in zip(lengths, h))
    # With identified terminals the quotient is a bouquet of cycles.
    # A one-edge survivor would be a loop and hence is not a flat complement.
    for h in product(*((0, *range(2, l + 1)) for l in lengths)):
        if kind == "theta" and 0 not in h or kind == "bouquet" and h == lengths:
            continue
        q = tuple(sorted(x for x in h if x))
        minors["bouquet", q] += prod(comb(l, x) for l, x in zip(lengths, h))
    f = [0] * (r + 1)
    for (k, q), count in minors.items():
        d = r - rank(k, q)
        assert d > 0
        c = count if d % 2 else -count
        for i, a in enumerate(augmented(k, q)):
            for j in range(d + 1):
                f[i + j] += c * a
    assert f == f[::-1]
    return tuple(f)

def gamma(f):
    r = len(f) - 1
    g = []
    for i in range(r // 2 + 1):
        g.append(f[i] - sum(a * comb(r - 2*j, i-j) for j, a in enumerate(g)))
    return tuple(g)

def variations(s):
    s = [a for a in s if a]
    return sum(a != b for a, b in zip(s, s[1:]))

@cache
def sturm(g):
    p = sp.Poly.from_list(g[::-1], t, domain=sp.QQ)
    sf = p.sqf_part()
    chain = sf.sturm()
    left = tuple(int(sp.sign(q.LC())) * (-1)**q.degree() for q in chain)
    right = tuple(int(sp.sign(q.eval(0))) for q in chain)
    return p.degree(), sf.degree(), variations(left), variations(right)

def parts(n, lo=1):
    if n == 0:
        yield ()
    for i in range(lo, n + 1):
        for rest in parts(n-i, i):
            yield (i,) + rest

def cleared(g, z):
    p, q = z.numerator, z.denominator
    d = len(g)-1
    return sum(c * p**j * q**(d-j) for j, c in enumerate(g))

rows = defaultdict(list)
bad, multiple = [], []
for n in range(3, 13):
    for u in parts(n - 2):
        for direct in (False, True):
            lengths = (1,) * direct + tuple(x+1 for x in u)
            if len(lengths) < 3:
                continue
            g = gamma(augmented("theta", lengths))
            # Independent signed linear chromatic coefficient, from conditioning
            # the two terminals to have equal or different colors.
            assert g[0] == prod(lengths) - prod(l-1 for l in lengths)
            d, ds, vl, vr = cert = sturm(g)
            rows[n].append((lengths, g, cert))
            if vl-vr != ds:
                bad.append((lengths, g, cert))
            if d != ds or d != (n-1)//2:
                multiple.append((lengths, g, cert))

print("n / unequal triples / unequal all arities / equal controls / Sturm histograms")
for n, row in sorted(rows.items()):
    print(n, sum(len(a)==3 and len(set(a))>1 for a,g,c in row),
          sum(len(set(a))>1 for a,g,c in row), sum(len(set(a))==1 for a,g,c in row),
          dict(Counter(c for a,g,c in row)))
print("failed", bad[:20], "total", len(bad))
print("repeated or degree drop", multiple[:20], "total", len(multiple))
print("largest adjacent collision proxy:",
      max((Fraction(4*g[i-1]*g[i+1], g[i]**2), a, i, g)
          for row in rows.values() for a,g,c in row for i in range(1,len(g)-1)))
print("example (2,4,7):", next(v for v in rows[12] if v[0] == (2,4,7)))

# Look for a single list of rational root separators per vertex count.
grid = sorted({-Fraction(p,q) for p in range(1,26) for q in range(1,81)})
for n, row in sorted(rows.items()):
    d = (n-1)//2
    polynomials = {g for a,g,c in row}
    cuts, last = [], -1
    for i in range(1,d):
        sign = (-1)**(d-i)
        inds = [j for j in range(last+1,len(grid))
                if all(sign*cleared(g,grid[j]) > 0 for g in polynomials)]
        if not inds:
            break
        # Use the first contiguous run, not another interval of the same sign.
        run = [inds[0]]
        for j in inds[1:]:
            if j != run[-1]+1:
                break
            run.append(j)
        last = min(run, key=lambda j: abs(grid[j].numerator)+grid[j].denominator)
        cuts.append(str(grid[last]))
    print("common interior cuts", n, cuts, "complete", len(cuts)==d-1)
```
