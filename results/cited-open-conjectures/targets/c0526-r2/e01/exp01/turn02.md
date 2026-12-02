```python
from fractions import Fraction
from itertools import accumulate
from math import comb, isqrt

# Count k-cliques in the complete r-partite graph on s vertices
# whose color classes differ in size by at most one.
def turan(s, r, k):
    a, b = divmod(s, r)
    return sum(comb(b, i) * comb(r-b, k-i) * (a+1)**i * a**(k-i)
               for i in range(k+1))

def triangle_capacity(B, r):
    lo, hi = 1, 2*isqrt(B+1) + 3
    assert turan(lo, r, 2) <= B < turan(hi, r, 2)
    while hi - lo > 1:
        s = (lo + hi) // 2
        if turan(s, r, 2) <= B:
            lo = s
        else:
            hi = s
    rem = B - turan(lo, r, 2)
    return turan(lo, r, 3) + turan(rem, r-1, 2), lo, rem

v = {m: (1,)*m for m in range(1, 5)}
early = {2: [], 3: []}
normalized_seeds = []
for n in range(1, 513):
    omega = {m: sum(row) for m, row in v.items()}
    v = {m: tuple(accumulate(row))[::-1] for m, row in v.items()}
    if n < 6:
        continue
    r = (n-2)//2
    g = []
    for i in range(min(r, 3)+1):
        h = sum((-1)**l * comb(n+1, l) * omega[i+1-l] for l in range(i+1))
        g.append(h - sum(comb(n-2-2*j, i-j)*a for j, a in enumerate(g)))
    V, B = g[1:3]
    E = turan(V, r, 2)
    assert 0 < B <= E
    if n < 32:
        early[2].append((Fraction(B, E), n, (r, V, B, E)))
    if n in (11, 12):
        assert V >= 11*r*r
        normalized_seeds.append(Fraction(omega[3], V*V))
    if r < 3:
        continue
    T = g[3]
    H, s, rem = triangle_capacity(B, r)
    assert 0 < T <= H
    if n < 32:
        early[3].append((Fraction(T, H), n, (r, V, B, T, s, rem, H)))

    # Tail upper bounds independent of the exact colored expansions.
    # From turn 1, over two steps Omega(3) grows by at most 6 and
    # floor(V^2/4) grows by at least 6. Over three steps L grows by
    # at least 10 and Omega(4) by at most 27, so q grows by at least 3q.
    if n in (32, 33, 34):
        L = omega[3] - (2*n-3)*omega[2]
        q = isqrt(L//3)
        assert 3*q*q <= B and q**3 <= H
        edge_margin = V*V//4 - 10*omega[3]
        triangle_margin = q**3 - 10*omega[4]
        assert min(edge_margin, triangle_margin) > 0
        print("tail seed (n,q,edge margin,triangle margin):",
              (n, q, edge_margin, triangle_margin))
    if n in (16, 32, 64, 128, 256, 512):
        def slack(cap, used):
            d = cap.bit_length() - used.bit_length()
            return d - int((used << d) > cap)
        print("n, exact FFK slack in whole bits (edges, triangles):",
              n, slack(E, B), slack(H, T))

for k, trials in early.items():
    peak = max(row[0] for row in trials)
    assert peak > Fraction(1, 10)
    print("sharp all-n utilization for face size", k, ":",
          [row for row in trials if row[0] == peak])
bound = Fraction(8, 3) * max(normalized_seeds)
assert bound < Fraction(160, 243)
print("uniform n>=11 upper bound on z2^2/A^2:", bound)
```
