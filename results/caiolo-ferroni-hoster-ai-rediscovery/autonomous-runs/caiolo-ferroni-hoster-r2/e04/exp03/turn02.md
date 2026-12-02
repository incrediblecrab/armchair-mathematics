```python
from math import comb, factorial, gcd, prod
from fractions import Fraction
from functools import lru_cache

R = 40
S = [[0]*(R+1) for _ in range(R+1)]
S[0][0] = 1
for n in range(1, R+1):
    for b in range(1, n+1):
        S[n][b] = b*S[n-1][b] + S[n-1][b-1]
A = [[(-1)**i*comb(e-i, i) for i in range(e//2+1)] for e in range(R+1)]

def compute(g):
    # D_r is fully marked Gamma; C_r is its decrease per missing mark.
    # A_e(t) = [e+1]_x/(1+x)^e, t=x/(1+x)^2.
    D, C, W = [None, [1]], [None, [0]], [1, 1]
    gp = [g**i for i in range(R+1)]
    out = {}
    for r in range(2, R+1):
        W = [(W[b-1] if b else 0) +
             ((1+b*g)*W[b] if b < r else 0) for b in range(r+1)]
        h = [(-1)**(r+1)*v for v in A[r-1]]
        c = [0]*len(h)
        for b in range(1, r):
            e = r-b
            # A missing mark forbids that singleton zero set. With zero
            # set empty it is inherited precisely if its block is a singleton.
            z = S[r-1][b]*gp[e-1]
            s = S[r-1][b-1]*gp[e]
            for i, (v, w) in enumerate(zip(D[b], C[b])):
                v, w = W[b]*v, z*v+s*w
                for j, a in enumerate(A[e]):
                    a = a if e % 2 else -a
                    h[i+j] += a*v
                    c[i+j] += a*w
        D.append(h)
        C.append(c)
        assert h[0] == prod(1+i*g for i in range(r))
        assert c[0] == prod(1+i*g for i in range(r-1))
        out[r] = ([v-r*w for v, w in zip(h, c)], h)
    return out

values = [compute(2+u) for u in range(R+1)]
for r, k, ref in [(9, 4, [24324300,1699988622,13411022368,17561954496,2079866880]),
                  (11, 5, [9820936125,1841827550772,36199727819280,145475803716576,121326314199552,10270723276800])]:
    lo, hi = values[0][r]
    assert [r*v for v in ref] == [(r-k)*a+k*b for a,b in zip(lo,hi)]

def interpolate(vals):
    diff, basis, ans = vals[:], [1], [0]*len(vals)
    for j in range(len(vals)):
        v, rem = divmod(diff[0], factorial(j))
        assert rem == 0
        for i, a in enumerate(basis):
            ans[i] += v*a
        basis = [a-j*b for a,b in zip([0]+basis, basis+[0])]
        diff = [b-a for a,b in zip(diff, diff[1:])]
    return ans

def homogeneous(row, f):
    # Evaluate at t=-f and clear the positive denominator.
    p, q = -f.numerator, f.denominator
    v, m = row[-1], 1
    for a in reversed(row[:-1]):
        m *= q
        v = p*v + a*m
    return v

def certificate(rows, r):
    d = len(rows[0])-1
    if any(row[0] <= 0 or row[-1] <= 0 for row in rows):
        return None
    if d <= 1:
        return []
    grid = {Fraction(1, i) for i in range(1, 65)}
    for e in range(-2*r-2, r+2):
        unit = Fraction(2**max(e,0), 8*2**max(-e,0))
        grid.update(i*unit for i in range(8,16))
    runs = [[1, None]]
    for f in sorted(grid):
        v = homogeneous(rows[0], f)
        sign = (v > 0) - (v < 0)
        if not sign or not all(sign*homogeneous(row, f) > 0 for row in rows[1:]):
            continue
        if sign != runs[-1][0]:
            runs.append([sign, f])
        elif len(runs) > 1:
            old = runs[-1][1]
            if (max(f.numerator, f.denominator), f.denominator, f.numerator) < (
                 max(old.numerator, old.denominator), old.denominator, old.numerator):
                runs[-1][1] = f
    if runs[-1][0] != (-1)**d:
        runs.append([(-1)**d, None])
    if len(runs) != d+1:
        return None
    return [f for sign, f in runs[1:-1]]

passed, failed = [], []
for r in range(2, R+1):
    d = (r-1)//2
    rows = []
    for side in range(2):
        cols = [interpolate([values[u][r][side][j] for u in range(r)])
                for j in range(d+1)]
        assert all(sum(a*R**i for i,a in enumerate(col)) == values[R][r][side][j]
                   for j,col in enumerate(cols))
        rows.extend(zip(*cols))
    sep = certificate(rows, r)
    if sep is None:
        failed.append(r)
    else:
        passed.append(r)
        if r in (9, 11, 21, 31, R):
            margins = [min(row[0] for row in rows)]
            margins.extend(min((-1)**i*homogeneous(row, f) for row in rows)
                           for i, f in enumerate(sep, 1))
            margins.append(min(row[-1] for row in rows))
            print("r", r, "endpoint coefficient rows", len(rows),
                  "separators (0 toward -infinity)", [str(-f) for f in sep],
                  "least signed margins", margins, flush=True)
print("All k, all g>=2 certified at ranks:", passed)
print("Ranks without this certificate (not counterexamples):", failed)
```
