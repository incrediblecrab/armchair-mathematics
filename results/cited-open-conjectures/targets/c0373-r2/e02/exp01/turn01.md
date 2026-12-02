```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="lis_tw_", dir="."))
module = work / "tw.py"
module.write_text(r'''
from decimal import Decimal as D, getcontext
import mpmath as mp

def airy_start(X, prec):
    getcontext().prec = prec
    with mp.workdps(prec + 12):
        return tuple(D(mp.nstr(mp.airyai(X, derivative=d), prec + 5))
                     for d in (0, 1))

def jet(s, a, b, N):
    # q'' = s*q + 2*q^3; v contains the Taylor coefficients of q^2.
    q = [a, b]
    v = []
    for i in range(N + 1):
        m = i // 2
        w = 2 * sum((q[r]*q[i-r] for r in range((i+1)//2)), D(0))
        if i % 2 == 0:
            w += q[m]*q[m]
        v.append(w)
        if i + 2 <= N:
            cubic = sum((q[r]*v[i-r] for r in range(i+1)), D(0))
            q.append((s*q[i] + (q[i-1] if i else 0) + 2*cubic)
                     / ((i+1)*(i+2)))
    return q, v

def horner(a, h):
    y = a[-1]
    for v in reversed(a[:-1]):
        y = y*h + v
    return y

def grid(X, lo, h, prec, N):
    # log F is initialized up to a common additive constant; this does not
    # affect any curvature or any sign in a finite-mesh test.
    s = D(X)
    a, b = airy_start(X, prec)
    logF = D(0)
    while s >= lo:
        q, v = jet(s, a, b, N)
        U = b*b - s*v[0] - v[0]*v[0]  # U'=-q^2; (log F)'=U
        yield s, q, v, U, logF
        if s == lo:
            break
        dh = -h
        logF += dh*(U - dh*horner([v[i]/((i+1)*(i+2))
                                    for i in range(N-1)], dh))
        a = horner(q, dh)
        b = horner([i*q[i] for i in range(1, N+1)], dh)
        s += dh

def log_second(z):
    # Taylor division for (log z)' = z'/z, then differentiate once.
    g = []
    for i in range(len(z)-1):
        cross = sum((z[r]*g[i-r] for r in range(1,i+1)), D(0))
        g.append(((i+1)*z[i+1] - cross)/z[0])
    return [(i+1)*g[i+1] for i in range(len(g)-1)]

def curvatures(v, U, depth):
    z = [U] + [-v[i]/(i+1) for i in range(2*depth+2)]
    g = log_second(z)
    B = [v[i]-g[i] for i in range(len(g))]  # B_j = C_j/2^j
    for j in range(depth+1):
        yield B[0]
        if B[0] <= 0 or j == depth:
            break
        g = log_second(B)
        B = [B[i]-g[i]/(1 << (j+1)) for i in range(len(g))]
''')

import sys
sys.path.insert(0, str(work.resolve()))
from tw import D, grid, curvatures

print("reusable module:", module.resolve(), flush=True)
data = [[] for _ in range(33)]
for s, q, v, U, logF in grid(38, D(-10), D(".25"), 124, 146):
    if s > 12:
        continue
    if not U > 0:
        raise ArithmeticError(("nonpositive U", s, U))
    if s == 0:
        print("at zero: q, q', U, f =", *(format(x, ".22g") for x in
              (q[0], q[1], U, U*logF.exp())), flush=True)
    for j, B in enumerate(curvatures(v, U, 32)):
        data[j].append((B,s))

for j, row in enumerate(data):
    if not row:
        continue
    B,s = min(row)
    bad = sorted(x for b,x in row if b <= 0)
    print(f"j={j:2} tested={len(row):2} min(C_j/2^j)={B:.15g} at {s}"
          + (f" nonpositive={len(bad)} first/last={bad[0]},{bad[-1]}" if bad else ""))
```
