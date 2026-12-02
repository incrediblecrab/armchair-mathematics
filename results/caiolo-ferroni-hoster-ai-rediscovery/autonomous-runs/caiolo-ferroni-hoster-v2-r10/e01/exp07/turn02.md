```python
from math import comb, factorial, gcd
from itertools import accumulate

R = 48

def sweep(q):
    b, T, out = [1], [[1]], {}
    for r in range(1, R + 1):
        a = 1 + (r - 1)*q
        b = [v*a + u for v, u in zip(b + [0], [0] + b)]
        delta = [0]*(r + 1)
        for k in range(r - 1):
            for j, v in enumerate(T[k]):
                c = b[k]*v
                delta[j + 1] += c
                delta[j + r - k] -= c
        T.append(list(accumulate(delta))[:r])
        if r < 8:
            continue
        H = T[r].copy()
        for k in range(r):
            for j, v in enumerate(T[k]):
                H[j] += b[k]*v
        assert H == H[::-1] and H[0] == b[0]
        g = []
        for j in range((r - 1)//2 + 1):
            g.append(H[j])
            for s in range(r - 2*j):
                H[j+s] -= g[-1]*comb(r-1-2*j, s)
        assert not any(H)
        out[r] = g
    return out

values = [sweep(q) for q in range(1, R + 2)]

def interpolate(vals):
    # From P(0),...,P(n) recover ordinary coefficients in increasing order.
    N, newton = len(vals)-1, []
    for j in range(N+1):
        a, rem = divmod(vals[0], factorial(j))
        assert not rem
        newton.append(a)
        vals = [v-u for u, v in zip(vals, vals[1:])]
    p = [newton[-1]]
    for j in reversed(range(N)):
        p = [u-j*v for u, v in zip([0]+p, p+[0])]
        p[0] += newton[j]
    return p

def certified_separators(rows, r, mesh):
    # rows[h][j]=[s^h z^j]Gamma(z,1+s). At z=-a/b certify
    # a strict sign for all s>=0 by checking all coefficients in s.
    d = len(rows[0])-1
    assert all(v[0] >= 0 and v[-1] >= 0 for v in rows)
    assert rows[0][0] > 0 and rows[0][-1] > 0
    points = [(0,1)]
    for e in range(-r, 2*r.bit_length()+4):
        for l in range(mesh, 2*mesh):
            a, b = l << max(e, 0), mesh << max(-e, 0)
            h = gcd(a,b)
            a, b = a//h, b//h
            sign = (-1)**len(points)
            weights = [(-a)**j*b**(d-j) for j in range(d+1)]
            for h, row in enumerate(rows):
                y = sign*sum(c*w for c,w in zip(row,weights))
                if y < 0 or (h == 0 and y == 0):
                    break
            else:
                points.append((-a,b))
                if len(points) == d:
                    return points + [("-inf",1)]
    return points

passed, partial = [], []
for r in range(8, R+1):
    # Each gamma coefficient has degree <= r-1 in m, by the corank recurrence.
    cols = [interpolate(list(v)) for v in zip(*(values[i][r] for i in range(r)))]
    assert [sum(c*R**h for h,c in enumerate(col)) for col in cols] == values[R][r]
    rows = list(zip(*cols))
    d = (r-1)//2
    pts = certified_separators(rows, r, 8)
    if len(pts) < d+1:
        pts = certified_separators(rows, r, 32)
    if len(pts) == d+1:
        passed.append(r)
        if r in (8,9,16,24,32,40,48):
            print("uniform certificate r, points z from 0 to -infinity:", r, pts, flush=True)
    else:
        partial.append((r, len(pts)-1, d))
print("ranks with d distinct negative roots certified for every real m>=1:", passed)
print("unresolved by common separators (rank, finite sign changes found, degree):", partial)
```
