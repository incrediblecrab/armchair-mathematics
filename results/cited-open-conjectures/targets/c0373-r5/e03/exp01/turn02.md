```python
from math import isqrt
from fractions import Fraction

def central_n(h):
    p = h + 24
    lo = sum(Fraction(1, (2*r+1)*4**r) for r in range(p))
    hi = lo + Fraction(4, 3*(2*p+1)*4**p)
    D = 1 << (h+36)
    t = isqrt(2*D*D)
    n0 = int((1 << h)*(3+2*Fraction(t, D))/hi)
    assert n0 == int((1 << h)*(3+2*Fraction(t+1, D))/lo)
    return n0

def ceildiv(x, y):
    return -((-x)//y)

def normalized_entry(n, k, D):
    # Integer enclosure of D*P[n,k]/B[k] from the finite alternating sum.
    assert 2*k > n
    tl = tu = lower = upper = D
    for b in range(1, n-k+1):
        l = k+b-1
        num = 2*l*(2*l+1)*(n-l)
        den = b*(l+k)*(l+1)**2
        tl, tu = tl*num//den, ceildiv(tu*num, den)
        if b % 2:
            lower, upper = lower-tu, upper-tl
        else:
            lower, upper = lower+tl, upper+tu
        if tu <= 2 and b < n-k:
            # Consecutive absolute term ratios are < 2*(n-k)/(k*(b+1))
            # from term b to b+1. The omitted tail has the next term's
            # sign and magnitude at most that of the current term.
            if b % 2:
                upper += tu
            else:
                lower -= tu
            break
    assert 0 < lower <= upper
    return lower, upper

def run(h, n):
    D = 1 << ((h+2)*(h+3)//2 + 8*h + 128)
    c = 2*n-isqrt(2*n*n)-1
    left, right = c-3, c+4
    start = left-h-2
    f = [normalized_entry(n, k, D) for k in range(start, right+h+3)]

    # x encloses D/R, with R=a[k]^2/(a[k-1]*a[k+1]).
    x = []
    for i in range(1, len(f)-1):
        k = start+i
        p, q = D*k*k*(n-k), (k+1)**2*(n-k+1)
        x.append((p*f[i-1][0]*f[i+1][0]//(q*f[i][1]**2),
                  ceildiv(p*f[i-1][1]*f[i+1][1], q*f[i][0]**2)))
    start += 1
    results = []
    for j in range(h+2):
        assert all(0 < lo <= hi < D for lo, hi in x), (h, n, j)
        if j >= h:
            v = x[left-start:right-start+1]
            assert len(v) == 8
            i = max(range(8), key=lambda t: v[t][0])
            assert all(i == t or v[i][0] > v[t][1] for t in range(8))
            lo, hi = v[i]
            scale = 10**12
            floor_ratio = scale*D//hi
            assert floor_ratio == scale*D//lo
            assert all(3*a > D or 3*b <= D for a, b in v)
            results.append((left+i, floor_ratio, sum(3*a > D for a,b in v)))
        if j == h+1:
            break
        # Exact identity x' = x^2*(1-x_left)*(1-x_right)/(1-x)^2
        # for the unscaled reciprocal ratios. All divisions round outwards.
        y = []
        for (al, au), (bl, bu), (cl, cu) in zip(x, x[1:], x[2:]):
            y.append((bl*bl*(D-au)*(D-cu)//(D*(D-bl)**2),
                      ceildiv(bu*bu*(D-al)*(D-cl), D*(D-bu)**2)))
        x = y
        start += 1
    return results

print("h n0 : #R_h<3 for s=-2..2 ; offsets of argmin from floor(alpha*n) ; "
      "smallest floor(10^12 R) at h,h+1 across all five windows", flush=True)
for h in [*range(6, 33), 40, 48, 64]:
    n0 = central_n(h)
    rows = [run(h, n) for n in range(n0-2, n0+3)]
    if h == 6:
        assert rows[-1] == [(202, 2995243083151, 8), (202, 8971121593163, 0)]
    offsets = [row[0][0]-(2*n-isqrt(2*n*n)-1)
               for n, row in zip(range(n0-2, n0+3), rows)]
    assert all(row[1][2] == 0 for row in rows)
    print(h, n0, [r[0][2] for r in rows], offsets,
          *(min(r[d][1] for r in rows) for d in (0,1)), flush=True)
```
