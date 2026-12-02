```python
from math import comb, factorial, gcd
from itertools import accumulate
from fractions import Fraction

R = 100
basis = {r: [[comb(r-1-2*i, j-i) for i in range(j)]
             for j in range((r-1)//2+1)] for r in range(1, R+1)}

def gammas(m):
    W, T, out = [1], [[1]], [()]
    for r in range(1, R+1):
        a = 1 + (r-1)*m
        W = [v+a*w for v,w in zip([0]+W, W+[0])]
        h, diff = [0]*r, [0]*(r+1)
        for k in range(r):
            d, w = r-k, W[k]
            for j,c in enumerate(T[k]):
                z = w*c
                h[j] += z
                diff[j+1] += z
                diff[j+d] -= z
        T.append(list(accumulate(diff[:-1])))
        h = [a+b for a,b in zip(h,T[-1])]
        assert h == h[::-1] and h[0] == W[0]
        g = []
        for j,row in enumerate(basis[r]):
            g.append(h[j]-sum(a*b for a,b in zip(g,row)))
        out.append(tuple(g))
    return out

values = {m:gammas(m) for m in [1,*range(3,R+4)]}
assert values[3][5] == (3640,21280,6160)
assert values[1][8] == (40320,2055688,10985234,7418160)
print("Whitney recurrence completed through rank", R, flush=True)

def parameter_rows(r):
    # Raw rows are [s^i] (r-1)! Gamma_r(t; 3+s).
    n = r-1
    a = [values[3+i][r] for i in range(r+1)]
    delta = []
    for k in range(r):
        delta.append(a[0])
        a = [tuple(y-x for x,y in zip(v,w)) for v,w in zip(a,a[1:])]
    assert not any(a[0])
    rows = [delta[n]]
    factor = 1
    for k in reversed(range(n)):
        factor *= k+1
        rows = [tuple(factor*x-k*y for x,y in zip(delta[k],rows[0]))] + [
            tuple(x-k*y for x,y in zip(v,w)) for v,w in zip(rows,rows[1:])
        ] + [rows[-1]]
    assert tuple(sum((-2)**i*row[j] for i,row in enumerate(rows))
                 for j in range(len(rows[0]))) == tuple(factorial(n)*v for v in values[1][r])
    return rows

def sign_at(f,p,b):
    v, shift = f[-1], 0
    for c in reversed(f[:-1]):
        shift += b
        v = (c << shift)-p*v
    return (v>0)-(v<0)

def witnesses(rows):
    rows = [tuple(v//c for v in f) for f in rows if (c:=gcd(*f))]
    d = len(rows[0])-1
    if not all(f[0]>0 and f[1]>0 and f[-2]>0 and f[-1]>0 for f in rows):
        return None
    tests = [rows[0],rows[-1],*rows[1:-1]] if len(rows)>1 else rows
    lo = min(f[0].bit_length()-f[1].bit_length() for f in tests)-4
    hi = max(f[-2].bit_length()-f[-1].bit_length() for f in tests)+4
    for bits in (4,7):
        pts, want = [], -1
        for e in range(lo,hi+1):
            b, sh = max(bits-e,0), max(e-bits,0)
            for j in range(1<<bits,2<<bits):
                p = j<<sh
                if all(sign_at(f,p,b)==want for f in tests):
                    pts.append(Fraction(p,1<<b))
                    if len(pts)==d-1:
                        return pts
                    want = -want
    return None

missing, braid_missing = [], []
for r in range(49,R+1):
    w = witnesses(parameter_rows(r))
    b = witnesses([values[1][r]])
    if w is None:
        missing.append(r)
    if b is None:
        braid_missing.append(r)
    if r in (49,60,70,80,90,100) or w is None or b is None:
        print("rank",r,"gamma degree",(r-1)//2,
              "uniform interior sign witnesses",None if w is None else len(w),
              "braid interior sign witnesses",None if b is None else len(b),flush=True)
    if r==R and w:
        print("rank 100 exact uniform witness magnitudes:",",".join(map(str,w)),flush=True)
print("Ranks 49..100 not certified for all real m>=3:",missing)
print("Ranks 49..100 not certified for m=1:",braid_missing)
```
