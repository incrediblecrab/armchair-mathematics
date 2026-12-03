```python
from itertools import product
from math import comb, prod
import numpy as np

def C2(n):
    return comb(n, 2) if n >= 2 else 0

def F(q, u):
    return sum(C2(q - 1 + b) - 3*C2(b - 1) for b in range(u + 1))

def h(s):
    return 3*(s//3 - s//4) - 2*int(s % 3 == 0)

def test(q):
    # Columns of U are (1,0,1), (0,1,0), (0,1,1).
    A, B, C = np.indices((q, q, q), dtype=np.int16)
    b = (-A-B-C) % q
    j = (A+B+C+b)//q
    x, y, z = (-A) % q, (-B-C) % q, (-C-A) % q
    lo, mid, hi = np.sort(np.stack((x,y,z)), axis=0)
    s = x+y+z
    shape = (lo == mid) & (hi < 2*lo) & (s <= q)
    central = np.zeros_like(A, dtype=bool)
    feasible = np.zeros_like(central)
    rows = []
    for m in range(q):
        L = m + (x-m)%q + (y-m)%q + (z-m)%q
        central |= (q < L) & (L <= 2*q)
        feasible |= ((3-j)*q < L) & (L <= (4-j)*q)
        if m < 4:
            continue
        u = q+3-m
        cap = b <= u
        eligible = np.bincount(j[cap], minlength=4)
        counts = tuple(map(int, np.bincount(j[cap & feasible], minlength=4)))
        holes = int(np.count_nonzero(~central))
        f = F(q,u)
        assert tuple(eligible[[0,2,3]]) == (1, f, comb(u,3))
        assert sum(eligible) == (u+1)*q*q
        assert counts[0] == 0 and counts[2] >= f-holes
        if 2*m >= q+2:
            predicted = shape & (s > 2*m-q)
            assert np.array_equal(~central, predicted), (q,m,"hole shape")
            assert holes == sum(h(v) for v in range(2*m-q+1,q+1))
            assert holes <= 3*sum(range(1,q//3+1)) < F(q,4)
            bound = f-holes
        else:
            bound = F(q,q-1)+f-q**3
            assert 8*bound >= 11*(q-3)*(q-1)
        assert counts[2] >= bound > 0
        rows.append((m,u,counts,holes,bound))
    least = min(rows, key=lambda r: sum(r[2]))
    print("q", q, "caps tested", len(rows), "min frame-independent bound", min(r[4] for r in rows),
          "min concrete J (m,J)", (least[0],sum(least[2])),
          "boundary (J0,J1,J2,J3), H2", rows[-1][2:4])
    if q in (9,27,81):
        for m,u,counts,holes,bound in rows:
            if q == 9 or m in (4,(q+1)//2,q-3,q-2,q-1):
                print("  m,u", (m,u), "J by split", counts, "H2", holes, "central bound", bound)
    return rows

def indexed(q,m):
    u = q+3-m
    n = [0]*4
    profiles = [0]*4
    for A,B,C in product(range(q), repeat=3):
        b = (-A-B-C)%q
        if b > u:
            continue
        j = (A+B+C+b)//q
        upper = comb(u,b)*prod(comb(q-1,v) for v in (A,B,C))
        found = False
        for t in range(m+1):
            lower = ((-A-t)%q,(-B-C-t)%q,(-C-A-t)%q)
            d = (4-j)*q-t-sum(lower)
            if 0 <= d < q:
                found = True
                n[j] += upper*comb(m,t)*prod(comb(q-1,v) for v in (d,*lower))
        profiles[j] += found
    return tuple(profiles),tuple(n)

for q in (5,7,9,11,13,17,25,27,49,81):
    rows = test(q)
    if q == 9:
        for m,u,counts,_,_ in rows:
            profiles,n = indexed(q,m)
            assert profiles == counts
            print("  indexed q=9 m", m, "N36 by split", n, "total", sum(n))
```
