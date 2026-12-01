```python
from collections import Counter
from functools import cache
from itertools import count, product
from math import comb
import sympy as sp

z = sp.Symbol("z")

def substates(y):
    return product(*(range(t + 1) for t in y))

@cache
def d(y):
    occupied = tuple(i for i, t in enumerate(y) if t)
    if len(occupied) == 2 and occupied != (2, 3) and all(y[i] >= 2 for i in occupied):
        return 3
    return min(4, sum(min(2, t) for t in y))

def weight(y, v):
    return (comb(y[0], v[0]) * comb(y[1], v[1]) *
            comb(y[2], v[2]) * comb(y[3], v[3]))

@cache
def interval(y):
    """Return (corank, H*_{E-Y,E}), or None if E-Y is not flat."""
    dy = d(y)
    if any(d(y[:i] + (t - 1,) + y[i+1:]) != dy for i, t in enumerate(y) if t):
        return None
    k = sum(y) - dy
    if k == 0:
        assert not any(y)
        return 0, (1,)

    # QH*=R: subtract each proper Q_j H_v using coefficient range additions.
    delta = [0] * (k + 2)
    for v in substates(y):
        if v == y:
            continue
        entry = interval(v)
        if entry is None:
            continue
        h, hv = entry
        j = k - h
        assert j > 0
        w = weight(y, v) * (1 if j % 2 else -1)
        for i, a in enumerate(hv):
            delta[i] += w * a
            delta[i + j + 1] -= w * a
    coeff = []
    running = 0
    for a in delta[:k+1]:
        running += a
        coeff.append(running)
    coeff[k] += (-1)**k
    assert coeff.pop() == 0 and coeff == coeff[::-1]
    return k, tuple(coeff)

def gamma(m):
    k, h = interval(m)
    assert k == 12
    # Independent constant check: T_M(1,0) = T_N(0,1).
    assert h[0] == sum((-1)**(4-sum(y)) * weight(m, y)
                       for y in substates(m) if d(y) == sum(y))
    rem = list(h)
    g = []
    for i in range(6):
        a = rem[i]
        g.append(a)
        for j in range(12 - 2*i):
            rem[i+j] -= a * comb(11 - 2*i, j)
    assert not any(rem)
    return tuple(g)

def variations(values):
    signs = [1 if v > 0 else -1 for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(g):
    p = sp.Poly.from_list(list(reversed(g)), z, domain=sp.QQ)
    s = p.exquo(p.gcd(p.diff()))
    seq = s.sturm()
    return p, (s.degree(),
               variations(f.LC() * (-1)**f.degree() for f in seq),
               variations(f.TC() for f in seq),
               variations(f.LC() for f in seq))

def canonical(m):
    return tuple(sorted(m[:2], reverse=True) + sorted(m[2:], reverse=True))

orbits = Counter(canonical((a, b, c, 16-a-b-c))
                 for a, b, c in product(range(2, 11), repeat=3) if 16-a-b-c >= 2)
assert (len(orbits), sum(orbits.values())) == (55, 165)
seeds = [(10, 2, 2, 2), (2, 2, 10, 2)]
rows = {}
polys = {}
hist = Counter()
for m in seeds + sorted(orbits.keys() - set(seeds)):
    g = rows[m] = gamma(m)
    p, stat = sturm(g)
    polys[m] = p
    hist[stat] += orbits[m]
    degree, left, zero, right = stat
    if m in seeds or left - zero < degree:
        print("profile", m, "Gamma ascending", g,
              "(deg S,V(-inf),V(0),V(+inf))", stat, flush=True)

print("seed constants", [rows[m][0] for m in seeds])
print("orbits", len(orbits), "distinct Gamma", len(set(rows.values())),
      "Sturm histogram (labeled)", dict(hist))
for f in (min, max):
    value = f(g[0] for g in rows.values())
    print(f.__name__, "constant", value, "at", [m for m, g in rows.items() if g[0] == value])

if all(deg == 5 and left-zero == 5 for deg, left, zero, right in hist):
    cuts = list(map(sp.Rational, ["-1", "-1/3", "-1/13", "-1/75"]))
    def sign_patterns(cuts):
        return {tuple(int(sp.sign(p.eval(c))) for c in cuts) for p in polys.values()}
    target = {(1, -1, 1, -1)}
    if sign_patterns(cuts) != target:
        boxes = [[ab for ab, mult in p.intervals(eps=sp.Rational(1, 10**9))]
                 for p in polys.values()]
        cuts = []
        for i in range(4):
            lo = max(b[i][1] for b in boxes)
            hi = min(b[i+1][0] for b in boxes)
            if lo >= hi:
                break
            for den in count(1):
                num = sp.floor(lo * den) + 1
                if num < hi * den:
                    cuts.append(sp.Rational(num, den))
                    break
    if len(cuts) == 4:
        print("common interior cuts, increasing", cuts, "exact signs", sign_patterns(cuts))
```
