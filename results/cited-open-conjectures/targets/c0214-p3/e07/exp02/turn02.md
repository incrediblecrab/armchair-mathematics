```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, lcm

cap = (16, 14, 12, 10, 8, 6, 4)
ends = {(p, e): tuple(2*(p-i)+1+b for i, b in enumerate(e))
        for p in (6, 7) for e in product((0, 1), repeat=p)}

def pad(a):
    return a + (0,) * (len(cap)-len(a))

def diagrams(lower, prefix=()):
    i = len(prefix)
    if i == len(cap):
        yield prefix
        return
    hi = min(cap[i], max(prefix[-1]-1, 0)) if i else cap[0]
    for x in range(lower[i], hi+1):
        yield from diagrams(lower, prefix+(x,))

def differences(v):
    c = []
    while v:
        c.append(v[0])
        v = [y-x for x, y in zip(v, v[1:])]
    return c

slopes = {}
ratios = []
for s in (2, 3, 4):
    mu = tuple(range(s, 0, -1))
    lower = pad(mu)
    states = list(diagrams(lower))
    idx = {a: i for i, a in enumerate(states)}
    terms = []
    for i, a in enumerate(states):
        # Exclude the events that a maximal cell is filled with t.
        # If precisely a specified subset is required to equal t (others
        # unrestricted), delete that subset and count fillings from [t].
        corners = [k for k, x in enumerate(a)
                   if x > lower[k] and (k == 6 or not a[k+1] or x > a[k+1]+1)]
        subs = [(a, 0)]
        for k in corners:
            subs += [(b[:k]+(b[k]-1,)+b[k+1:], 1-parity) for b, parity in subs]
        plus, minus = [], []
        for b, parity in subs[1:]:
            h = idx[b]
            assert h < i
            (plus if parity else minus).append(h)
        terms.append((plus, minus))

    deg = {key: sum(a)-sum(mu) for key, a in ends.items()}
    at = {key: idx[pad(a)] for key, a in ends.items()}
    values = {key: [0] for key in ends}
    f = [0]*len(states)
    f[idx[lower]] = 1
    get = f.__getitem__
    for t in range(1, max(deg.values())+2):
        for i, (plus, minus) in enumerate(terms):
            f[i] += sum(map(get, plus)) - sum(map(get, minus))
        for key, h in at.items():
            values[key].append(f[h])

    for key, v in values.items():
        p, e = key
        d = deg[key]
        c = differences(v[:d+2])
        assert c[0] == c[d+1] == 0 and min(c[1:d+1]) > 0
        # Differentiate the Lagrange interpolant at zero, using only
        # the directly counted original-shape values at 1,...,d.
        slope = sum(Fraction((-1)**(t-1)*comb(d,t)*v[t], t) for t in range(1,d+1))
        assert slope == sum(Fraction((-1)**(j-1)*c[j], j) for j in range(1,d+1))
        rv = [0]+[v[t]-v[t-1] for t in range(1,d+1)]
        r = differences(rv)
        assert r[d] == 0 and all(c[j] == r[j]+r[j-1] for j in range(1,d+1))
        reduced = sum(Fraction((-1)**(j-1)*r[j], j) for j in range(1,d))
        assert slope == sum(Fraction((-1)**(j-1)*r[j], j*(j+1)) for j in range(1,d))
        slopes[s, p, e] = slope
        ratios.append((slope/reduced, s, ends[key], slope, reduced))
        if slope < 0 or reduced < 0:
            print("negative", ends[key], mu, slope, reduced, "C(R)", r[:d])
        if s == 2 and p == 7 and all(e):
            assert (r[1], r[2], r[3], r[d-1]) == (
                1, 19428, 76992495, 97643840217728024663704418102052307200)
            H = lcm(*range(1,d+1))
            print("extremal original", ends[key], mu, "d", d, "Omega(0..3)", v[:4],
                  "signed Lagrange numerator", int(H*slope), "denominator", H,
                  "slope", slope, "removed slope", reduced)
    for p in (6, 7):
        group = [v for (ss, pp, e), v in slopes.items() if (ss, pp) == (s, p)]
        assert len(group) == 2**p
        print("s,p", s, p, "direct slope interval", str(min(group)), str(max(group)),
              "distinct", len(set(group)), "min multiplicity", group.count(min(group)))

for p in (6, 7):
    for s in (2, 3):
        signs = Counter()
        for e in product((0, 1), repeat=p):
            delta = slopes[s+1,p,e]-slopes[s,p,e]
            signs[(delta>0)-(delta<0)] += 1
        print("s to s+1", s, "p", p, "sign counts", dict(signs))
print("original vs removed slope sign counts",
      dict(Counter((z>1)-(z<1) for z,*_ in ratios)))
for label, row in (("strongest suppression", min(ratios)), ("strongest increase", max(ratios))):
    z, s, a, slope, reduced = row
    print(label, "ratio", str(z), "s", s, "lambda", a, "slopes", str(slope), str(reduced))
```
