```python
from fractions import Fraction
from itertools import combinations
from math import comb, factorial

N = 48
cuts = (4, 8, 16, 24)
fac = [factorial(i) for i in range(3*N + 1)]
weight = [tuple((-1)**k * fac[k] * fac[d-1-k] for k in range(d))
          for d in range(3*N + 1)]

# Pack descent polynomials in base 2^256. Even the total number of row
# words is at most 3^d, so addition cannot carry between coefficients.
bits = 256
assert 3**(3*N) < 1 << bits
zero = (0, 0, 0)

def unpack(p):
    n = (p.bit_length() + bits - 1) // bits
    raw = p.to_bytes(32*n, "little")
    return [int.from_bytes(raw[i:i+32], "little") for i in range(0, len(raw), 32)]

def update(table, key, value, shape):
    old = table.get(key)
    if old is None or value < old[0]:
        table[key] = (value, shape, 1)
    elif value == old[0]:
        table[key] = (value, min(shape, old[1]), old[2]+1)

by_width, by_cut_width, by_cut = {}, {}, {}
witness = {}
for s in cuts:
    prev = {}
    signs = [0, 0, 0]  # negative, zero, positive
    for A in range(s, N+1):
        curr = {}
        for B in range(A):
            for C in range(max(1, B)):
                if (A, B, C) == (s, 0, 0):
                    p = (1, 0, 0)  # initial sentinel: no first-step descent
                else:
                    x = prev.get((B, C), zero)
                    y = curr.get((B-1, C), zero)
                    z = curr.get((B, C-1), zero)
                    p = (x[0] + ((x[1] + x[2]) << bits),
                         y[0] + y[1] + (y[2] << bits),
                         sum(z))
                curr[B, C] = p
                if A < 12 or C < s+2:
                    continue
                d = A+B+C-s
                ak = unpack(sum(p))
                assert ak[0] == 1 and len(ak) <= d
                scaled = sum(a*b for a, b in zip(ak, weight[d]))
                slope = Fraction(scaled, fac[d])
                signs[1 + (scaled > 0) - (scaled < 0)] += 1
                w = C+2-s
                shape = (s, A, B, C)
                if s not in by_cut or slope < by_cut[s][0]:
                    witness[s] = ak
                update(by_cut, s, slope, shape)
                update(by_cut_width, (s, w), slope, shape)
                update(by_width, w, slope, shape)
        prev = curr
    expected = sum(A >= 12 for C, B, A in combinations(range(s+2, N+1), 3))
    assert sum(signs) == expected
    v, shape, ties = by_cut[s]
    print("cut", s, "negative/zero/positive", *signs,
          "minimum", str(v), "at", shape, "ties", ties)

print("width | exact minimum | (s,A,B,C) | multiplicity")
for w, (v, shape, ties) in sorted(by_width.items()):
    print(w, v, shape, ties)
for s in cuts:
    print("cut", s, "minimizing (A,B) pairs across widths:",
          sorted({shape[1:3] for (cut,w), (v,shape,ties) in by_cut_width.items()
                  if cut == s}))

def filling_count(shape, t):
    s, A, B, C = shape
    ends = (A-1, B-1, C-1)
    starts = (s-1, 0, -1)
    def paths(dx, dy):
        return comb(dx+dy, dx) if dx >= 0 and dy >= 0 else 0
    total = 0
    for a in range(t):  # condition on f(2,2), then delete precisely that cell
        lower = (1, a+2, a+3)
        (p,q,r), (u,v,w), (x,y,z) = [
            [paths(end-start, t+i-lo) for start,lo in zip(starts, lower)]
            for i,end in enumerate(ends)]
        total += p*(v*z-w*y) - q*(u*z-w*x) + r*(u*y-v*x)
    return total

for s in cuts:
    slope, shape, _ = by_cut[s]
    _, A, B, C = shape
    d = A+B+C-s
    ak = witness[s]
    vals = [filling_count(shape, t) for t in range(d+2)]
    assert all(v == sum(a*comb(t+d-1-k, d) for k,a in enumerate(ak))
               for t,v in enumerate(vals))
    diffs = vals
    cj = []
    for j in range(1, d+2):
        diffs = [b-a for a,b in zip(diffs, diffs[1:])]
        cj.append(diffs[0])
    independent = sum(Fraction((-1)**(j-1)*c, j)
                      for j,c in enumerate(cj, 1))
    assert cj[-1] == 0 and cj[-2] == sum(ak) and independent == slope
    print("independent check", shape, "area", d, "Omega(0..3)", vals[:4],
          "finite-difference slope", str(independent))
    if slope < 0:
        print("NEGATIVE CERTIFICATE", shape, "A_k", ak,
              "d! times slope", slope*fac[d], "C_1..C_d", cj[:-1])
```
