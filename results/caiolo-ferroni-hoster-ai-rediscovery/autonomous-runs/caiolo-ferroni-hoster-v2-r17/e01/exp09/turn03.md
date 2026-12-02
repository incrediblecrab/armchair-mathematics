```python
from math import comb, factorial, gcd
from itertools import accumulate
from fractions import Fraction

R = 48

def gammas(R, m):
    W, T = [1], [[1]]
    for r in range(1, R + 1):
        a = 1 + (r-1)*m
        W = [v + a*w for v, w in zip([0]+W, W+[0])]
        diff = [0]*(r+1)
        for k in range(r-1):
            for j, c in enumerate(T[k]):
                z = W[k]*c
                diff[j+1] += z
                diff[j+r-k] -= z
        T.append(list(accumulate(diff[:-1])))
        h = T[r].copy()
        for k in range(r):
            for j, c in enumerate(T[k]):
                h[j] += W[k]*c
        assert h == h[::-1] and h[0] == W[0]
        g = []
        for j in range((r-1)//2+1):
            g.append(h[j] - sum(c*comb(r-1-2*i, j-i) for i, c in enumerate(g)))
        yield tuple(g)

data = {m: list(gammas(R, m)) for m in [1, *range(3, 3+R+1)]}
assert data[3][4] == (3640, 21280, 6160)
assert data[1][7] == (40320, 2055688, 10985234, 7418160)
print("exact rank recurrence complete", flush=True)

def power_rows(r):
    # Rows are coefficients of s^j in (r-1)! Gamma_r(t; 3+s).
    # In a chain, Whitney factors have m-degree at most the rank drop;
    # the last positive drop to corank zero saves one degree.
    n = r-1
    a = [data[3+i][n] for i in range(r+1)]
    delta = []
    for k in range(r):
        delta.append(a[0])
        a = [tuple(y-x for x,y in zip(v,w)) for v,w in zip(a,a[1:])]
    assert not any(a[0])
    rows = [delta[n]]
    for k in reversed(range(n)):
        c = factorial(n)//factorial(k)
        rows = [tuple(c*u-k*v for u,v in zip(delta[k], rows[0]))] + [
            tuple(x-k*y for x,y in zip(v,w)) for v,w in zip(rows,rows[1:])
        ] + [rows[-1]]
    # Independent evaluation at m=1, outside the interpolation nodes.
    assert tuple(sum((-2)**i*row[j] for i,row in enumerate(rows))
                 for j in range(len(rows[0]))) == tuple(factorial(n)*v for v in data[1][n])
    return rows

def primitive(f):
    g = gcd(*f)
    return tuple(c//g for c in f) if g else tuple(f)

def sign_at(f, p, b):
    # t=-p/2^b, multiplied by a positive denominator.
    h, shift = f[-1], 0
    for c in reversed(f[:-1]):
        shift += b
        h = -p*h + (c << shift)
    return (h > 0) - (h < 0)

def separators(rows, r, bits):
    rows = [primitive(f) for f in rows if any(f)]
    d = len(rows[0])-1
    if not all(f[0] > 0 and f[-1] > 0 for f in rows):
        return None
    tests = [rows[0], *rows[-1:], *rows[1:-1]] if len(rows)>1 else rows
    pts, want = [], -1
    for e in range(-2*r, 2*r.bit_length()+8):
        for j in range(1<<bits, 2<<bits):
            p, b = j << max(e-bits, 0), max(bits-e, 0)
            if all(sign_at(f,p,b) == want for f in tests):
                pts.append(Fraction(p, 1<<b))
                if len(pts) == d-1:
                    return pts
                want = -want
    return None

def find(rows,r):
    pts = separators(rows,r,4)
    return separators(rows,r,7) if pts is None else pts

unresolved, braid_misses = [], []
for r in range(8, R+1):
    rows = power_rows(r)
    pts = find(rows,r)
    braid = find([data[1][r-1]],r)
    if pts is None:
        unresolved.append(r)
    if braid is None:
        braid_misses.append(r)
    if r in (8,16,24,32,40,48):
        print("r",r,"gamma degree",(r-1)//2,
              "ALL real m>=3 certified:",pts is not None,
              "m=1 certified:",braid is not None,flush=True)
        if r in (8,48) and pts is not None:
            print("interior uniform witnesses, magnitudes:",
                  ", ".join(map(str,pts)),flush=True)
print("Ranks 8..48 without a uniform certificate:",unresolved)
print("Ranks 8..48 without a braid certificate:",braid_misses)
```
