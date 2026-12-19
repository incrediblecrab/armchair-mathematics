```python
from math import gcd

def s(k):
    return 3*k - (2 if k % 2 else 1)

def T(k):
    return (s(k)**2 - 1) // 24

units = [x for x in range(1, 120) if gcd(x, 120) == 1]
residues = sorted({x*x % 120 for x in units})
assert residues == [1, 49]

rows = []
for a in residues:
    r = [x for x in units if x*x % 120 == a]
    assert len(r) == 16
    print("residue", a, "roots", r)
    for j in range(16):
        for i, x in enumerate(r):
            wraps, m = divmod(i+j, 16)
            y = r[m] + 120*wraps
            assert (y*y - x*x) % 120 == 0
            # At k=16h+j+1, the span minus T(k) is 24h^2+B*h+C.
            B = 2*y - 4*s(j+1)
            C = (y*y - x*x)//120 - T(j+1)
            rows.append((a, j, x, y, B, C))

print("quadratics:", len(rows))
for a in residues:
    rr = [row for row in rows if row[0] == a]
    print(a, "min D(0) by j=0..15:",
          [min(C for _, t, _, _, _, C in rr if t == j) for j in range(16)])
    print(a, "least D(h+1)-D(h) over all starts, j, h>=0:",
          min(24+B for _, _, _, _, B, _ in rr))

assert min(24+B for _, _, _, _, B, _ in rows) > 0
for cutoff in [5, 13]:
    records = []
    for a, j, x, y, B, C in rows:
        # Strict increase leaves only the first admissible h for each quadratic.
        h = max(0, (cutoff - (j+1) + 15)//16)
        k = 16*h+j+1
        z = 120*h+y
        H = (z*z-x*x)//120
        D = 24*h*h+B*h+C
        assert D == H-T(k) and k >= cutoff
        records.append((D, k, a, x, z, H, T(k)))
    best = min(row[0] for row in records)
    print("k >=", cutoff, "minimizers (excess,k,residue,first,last,H,T):",
          [row for row in records if row[0] == best])

print("k=13 best (H,residue,first,last) per residue:",
      [min(((y*y-x*x)//120, a, x, y)
           for a, j, x, y, B, C in rows if a == residue and j == 12)
       for residue in residues], "benchmark T:", T(13))
```
