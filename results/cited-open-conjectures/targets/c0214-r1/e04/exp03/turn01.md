```python
from fractions import Fraction
from itertools import combinations
from math import factorial
import numpy as np

def parts(x):
    return tuple(p for p in range(x.bit_length(), 0, -1) if x & (1 << (p-1)))

def diagram(n, x):
    return sum(((1 << p)-1) << (i*(n+1)+i) for i, p in enumerate(parts(x)))

def connected(shape, stride):
    seen = shape & -shape
    while True:
        nxt = shape & (seen | (seen << 1) | (seen >> 1) |
                       (seen << stride) | (seen >> stride))
        if nxt == seen:
            return bool(seen) and seen == shape
        seen = nxt

def bitset(flags):
    return int.from_bytes(np.packbits(flags, bitorder="little").tobytes(), "little")

def indices(bits):
    while bits:
        b = bits & -bits
        yield b.bit_length()-1
        bits ^= b

def select(n):
    full = (1 << n)-1
    masks = np.arange(full+1, dtype=np.int32)
    count = np.zeros_like(masks)
    size = np.zeros_like(masks)
    bounds = []
    for depth, p in enumerate(range(n, 0, -1), 1):
        bit = (masks >> (p-1)) & 1
        count += bit
        size += p*bit
        bounds.append([bitset((lo <= count) & (count <= depth-lo))
                       for lo in range(depth//2+1)])
    # The absolute middle rank is independent of mu.
    middle = bitset(size == (n*(n+1)//2)//2)
    universe = (1 << (full+1))-1

    def interval(x):
        # Containment is equivalent to comparing counts of parts >= p for every p.
        I, lo = universe, 0
        for i, layer in enumerate(bounds):
            lo += (x >> (n-1-i)) & 1
            if lo >= len(layer):
                return 0
            I &= layer[lo]
        return I

    eligible, connected_counts = [], []
    contained = 0
    for comb in combinations(range(1, n), (n-4)//2):
        x = sum(1 << (p-1) for p in comb)
        I = interval(x)
        if not I:
            continue
        contained += 1
        y = full ^ x
        bottom, top = diagram(n, x), diagram(n, y)
        assert bottom & top == bottom
        if not connected(top ^ bottom, n+1):
            continue
        total = I.bit_count()
        connected_counts.append((total, parts(x)))
        if total <= 2048:
            eligible.append(((I & middle).bit_count(), parts(x), total, x))
    eligible.sort(key=lambda r: (-r[0], r[1]))
    print("SCREEN", n, "contained", contained, "connected", len(connected_counts),
          "minimum connected (ideals,mu)", min(connected_counts, default=None),
          "eligible", len(eligible), "tested", min(12, len(eligible)))
    if len(eligible) >= 12:
        cutoff = eligible[11][0]
        print("CUTOFF", n, cutoff, "tied", sum(r[0] == cutoff for r in eligible),
              "tie break: lexicographically increasing decreasing-part tuple mu")
    return [(x, mid, total, interval(x)) for mid, mu, total, x in eligible[:12]]

def test(n, x, mid, total, I):
    full = (1 << n)-1
    y = full ^ x
    ids = list(indices(I))
    pos = {u:i for i,u in enumerate(ids)}
    assert (ids[0], ids[-1]) == (x, y) and len(ids) == total
    dual = [pos[u ^ full] for u in ids]
    bottom = diagram(n, x)
    shapes = [diagram(n, u) ^ bottom for u in ids]
    index = {s:i for i,s in enumerate(shapes)}
    m = shapes[-1].bit_count()
    assert mid == sum(s.bit_count() == m//2 for s in shapes)

    # Each inclusion A <= B has exactly one path adding B\A in row-major order.
    edges = []
    for j in indices(shapes[-1]):
        b = 1 << j
        edges.append([(index[s ^ b], i) for i,s in enumerate(shapes)
                      if s & b and (s ^ b) in index])

    ds = (2, 4, 8, 16)
    fact = factorial(m)
    den = {d: fact*d**m for d in ds}
    weight = den.copy()
    values = {d:[den[d]]+[0]*(total-1) for d in ds}
    row = [1]+[0]*(total-1)
    c = [0]
    for k in range(1, m+1):
        zrow = row.copy()
        for edge in edges:
            for a,b in edge:
                zrow[b] += zrow[a]
        row = [z-v for z,v in zip(zrow, row)]  # multiply by Z-I
        c.append(row[-1])
        for d in ds:
            weight[d], rem = divmod(weight[d]*(1-(k-1)*d), k*d)
            assert rem == 0
            w, vals = weight[d], values[d]
            for i,v in enumerate(row):
                if v:
                    vals[i] += w*v
    assert c[1] == 1 and 2*c[1]+c[2] == total and c[m] > 0

    endpoint = {1:Fraction(c[1])}
    margins, ratios = {}, {}
    for d in ds:
        vals, B = values[d], den[d]
        endpoint[d] = Fraction(vals[-1], B)
        interior = sum(vals[i]*vals[dual[i]] for i in range(1, total-1))
        margins[d] = endpoint[d//2] - Fraction(interior, B*B)
        assert margins[d] == 2*endpoint[d]
        if endpoint[d//2] > 0:
            ratios[d] = margins[d]/endpoint[d//2]

    # Integer monomial coefficients after multiplying the polynomial by m!.
    coeff, falling = [0]*(m+1), [1]
    for k in range(1, m+1):
        falling = [(falling[j-1] if j else 0) -
                   (k-1)*(falling[j] if j < k else 0) for j in range(k+1)]
        scale = c[k]*(fact//factorial(k))
        for j,v in enumerate(falling):
            coeff[j] += scale*v
    L = sum(Fraction((-1)**(k-1)*c[k], k) for k in range(1, m+1))
    assert coeff[0] == 0 and Fraction(coeff[1], fact) == L and sum(coeff) == fact
    assert sum(v << j for j,v in enumerate(coeff)) == total*fact
    bad = [(j, str(Fraction(v, fact))) for j,v in enumerate(coeff) if v < 0]
    if bad:
        print("COUNTEREXAMPLE", "lambda", parts(y), "mu", parts(x),
              "negative coefficients", bad, "c_0,...,c_m", c)
    return dict(n=n, mu=parts(x), lam=parts(y), m=m, mid=mid, total=total,
                L=L, margins=margins, ratios=ratios,
                signs=tuple(sum((v>0)-(v<0) == s for v in coeff[1:]) for s in (1,0,-1)))

results = []
for n in (12, 14, 16):
    group = [test(n, *r) for r in select(n)]
    results.extend(group)
    for r in group:
        print("TEST", n, "mu", r["mu"], "cells", r["m"], "middle", r["mid"],
              "ideals", r["total"], "linear", str(r["L"]))
    if group:
        r = min(group, key=lambda a:a["L"])
        print("MIN_LINEAR", n, r["mu"], str(r["L"]))

if results:
    print("COEFFICIENTS (positive,zero,negative), excluding constants:",
          tuple(sum(r["signs"][i] for r in results) for i in range(3)))
    for d in (2,4,8,16):
        r = min(results, key=lambda a:a["margins"][d])
        ms = [a["margins"][d] for a in results]
        print("MARGIN", "q=1/"+str(d), "positive/zero/negative",
              (sum(v>0 for v in ms), sum(v==0 for v in ms), sum(v<0 for v in ms)),
              "min", str(r["margins"][d]), "N,mu", r["n"], r["mu"])
    r, d = min(((a,d) for a in results for d in a["ratios"]),
               key=lambda z:z[0]["ratios"][z[1]])
    print("SMALLEST margin/f_lambda(2q)", str(r["ratios"][d]),
          "q=1/"+str(d), "lambda", r["lam"], "mu", r["mu"])
```
