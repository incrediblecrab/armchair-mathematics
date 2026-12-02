```python
from functools import cache
from itertools import product
from math import comb, prod

# Keep all six multiplicities symbolic, in the basis prod_J binom(n_J,e_J).
# A hexadecimal digit stores one exponent (each is at most 6).
J = (1, 2, 4, 3, 6, 5)
cap = [sum(c for b, c in zip((1, 2, 4), (2, 3, 4)) if S & b)
       for S in range(8)]

def inside(R, S):
    return R & S == R

def digits(e):
    return tuple((e >> (4*j)) & 15 for j in range(6))

shapes = {}
for S in range(8):
    for R in range(8):
        if not inside(R, S):
            continue
        js = [j for j in range(6) if inside(J[j], S) and not inside(J[j], R)]
        tests = [([h for h, j in enumerate(js) if inside(J[j], U)], cap[U]-cap[R])
                 for U in range(8) if R != U and inside(R, U) and inside(U, S)]
        shapes[S, R] = []
        for k in product(*(range(cap[R | J[j]]-cap[R]) for j in js)):
            if all(sum(k[h] for h in hs) < bound for hs, bound in tests):
                shapes[S, R].append((sum(v << (4*j) for j, v in zip(js, k)), sum(k)))

@cache
def window(f, d):
    return tuple(sum(f[max(0, k-d):k+1]) for k in range(len(f)+d))

@cache
def polynomial(S, i, chow=False):
    # Lower interval: full matroid on S plus i coloops. Compute F=K^{-1}
    # from F*K=delta, or H*=F*T at the final interval. Eliminating the top
    # F term in F*T replaces 1+...+x^d by 1+...+x^(d-1) on proper flats.
    m = cap[S]+i
    if not m:
        return {0: (1,)}
    result = {}
    for R in range(8):
        for e, j in shapes.get((S, R), ()):
            for p in range(i+1):
                d = m-cap[R]-j-p
                if not d:
                    continue
                assert d > 0
                w = (-1)**(d+1) * comb(i, p)
                for b, f in polynomial(R, j+p).items():
                    # b uses only classes inside R; e uses only classes outside R.
                    assert all(not (v and u) for v, u in zip(digits(e), digits(b)))
                    row = result.setdefault(b+e, [0]*(m+1-int(chow)))
                    for h, v in enumerate(window(f, d-int(chow))):
                        row[h] += w*v
    return {e: tuple(row) for e, row in result.items() if any(row)}

def gamma(h):
    rem = list(h)
    g = []
    for i in range(5):
        g.append(rem[i])
        for j in range(9-2*i):
            rem[i+j] -= g[i]*comb(8-2*i, j)
    assert not any(rem)
    return tuple(g)

raw = {e: gamma(row) for e, row in polynomial(7, 0, True).items()}

def evaluate(n):
    rows = [(g, prod(comb(nj, k) for nj, k in zip(n, digits(e))))
            for e, g in raw.items()]
    return tuple(sum(g[i]*w for g, w in rows) for i in range(5))

assert evaluate((2, 3, 4, 1, 1, 1)) == (131, 47580, 892015, 2193796, 434051)
assert evaluate((20, 3, 40, 50, 70, 60)) == (
    187603200573895, 46895754408297860, 719867506575259393,
    1524014326919486649, 266135122296131376)
print("unshifted support, maximum total degree:", len(raw), max(sum(digits(e)) for e in raw))

def shift(base):
    table = raw
    for j, n0 in enumerate(base):
        new = {}
        for e, g in table.items():
            k = digits(e)[j]
            # Vandermonde: binom(n0+y,k) = sum_h binom(n0,h) binom(y,k-h).
            for h in range(min(n0, k)+1):
                w = comb(n0, h)
                row = new.setdefault(e-(h << (4*j)), [0]*5)
                for t in range(5):
                    row[t] += w*g[t]
        table = {e: g for e, g in new.items() if any(g)}
    return table

def margins(g):
    def val(den):
        return sum(v*(-1)**i*den**(4-i) for i, v in enumerate(g))
    return (g[4], -val(1), val(4), -val(32), g[0])

for base in ((2, 3, 4, 1, 1, 1), (2, 3, 4, 0, 0, 0)):
    table = shift(base)
    assert tuple(table[0]) == evaluate(base)
    rows = {e: margins(g) for e, g in table.items()}
    print("base", base, "support", len(rows), "base gamma", table[0])
    print("constant margins [lc, -G(-1), 4^4 G(-1/4), -32^4 G(-1/32), G(0)]:", rows[0])
    print("minimum / zero counts / negative counts by margin:",
          [(min(c), c.count(0), sum(v < 0 for v in c)) for c in zip(*rows.values())])
    bad = sorted((digits(e), r) for e, r in rows.items() if min(r) < 0)
    print("first obstructing rows:", bad[:3])
```
