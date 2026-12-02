```python
from math import factorial
from hashlib import sha256

def deficits(s, r):
    assert s >= 2*r
    b = [0] * (r + 1)
    w = 1  # binom(s,j)^2 * j!, initially j=0
    for j in range(r + 1):
        term = w
        b[j] += term
        L = 2*(s-j) - 1
        for k in range(1, r-j+1):
            term = -term * (L-k+1) // k
            b[j+k] += term
        w = w * (s-j)**2 // (j+1)
    return b

assert deficits(8, 4) == [1, 49, 841, 6105, 17557]

rays = (160, 176)
start = {r: (2*r+8)//8 for r in rays}
samples = {r: [] for r in rays}
for t in range(min(start.values()), max(start[r]+2*r for r in rays)):
    active = [r for r in rays if start[r] <= t < start[r]+2*r]
    m, n = 8*t, 9*t
    left, right, base_l, base_r = [
        deficits(s, max(active)) for s in (m-1, n+1, m, n)
    ]
    for r in active:
        A = sum(left[a]*right[r-a] for a in range(r+1))
        B = sum(base_l[a]*base_r[r-a] for a in range(r+1))
        samples[r].append((A-B, B))

for r in rays:
    t0 = start[r]
    rows = samples[r]
    col = [D for D, B in rows]
    print("r, first t, last t:", r, t0, t0+len(col)-1)
    print("sample signs (negative, zero, positive):",
          sum(v < 0 for v in col), col.count(0), sum(v > 0 for v in col))
    for i, (D, B) in enumerate(rows):
        if D < 0:
            t = t0+i
            print("witness (m,n,d,A,B,D):", 8*t, 9*t, 17*t-r, D+B, B, D)
            break

    newton = []
    while col:
        newton.append(col[0])
        col = [y-x for x, y in zip(col, col[1:])]
    assert len(newton) == 2*r
    assert newton[-1]*factorial(r-1) == 2*145**(r-1)*factorial(2*r-1)
    print("Newton signs (negative, zero, positive):",
          sum(v < 0 for v in newton), newton.count(0), sum(v > 0 for v in newton))
    print("nonpositive Newton orders:", [k for k,v in enumerate(newton) if v <= 0])
    print("SHA256 of newline-joined decimal Newton coefficients:",
          sha256("\n".join(map(str, newton)).encode("ascii")).hexdigest())
    print("floor(10^9 D/B) at first and last t:",
          [10**9*D//B for D,B in (rows[0], rows[-1])])
    print("strict D/B decreases:", sum(D1*B2 > D2*B1
          for (D1,B1),(D2,B2) in zip(rows, rows[1:])), "of", len(rows)-1)
```
