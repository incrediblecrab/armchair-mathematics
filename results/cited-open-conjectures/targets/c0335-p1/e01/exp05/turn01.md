```python
from fractions import Fraction

def quotient(b, h, u, v, complete):
    r = u + v - b
    groups = ([(0, b, b), (1, r, b), (1, b-r, 0)] if complete
              else [(0, b, u), (1, b, v)])
    cells = [(0, -1, 0, 1), (1, -2, 0, 1)]
    sizes = {}
    for g, (side, branches, children) in enumerate(groups):
        counts = [branches * b**(j-1) for j in range(1, h)]
        counts.append(counts[-1] * children)
        for j, m in enumerate(counts, 1):
            if m:
                cells.append((side, g, j, m))
                sizes[g, j] = m

    Q = []
    for side, g, i, _ in cells:
        row = []
        for other, k, j, m in cells:
            d = m * (i + j + (side != other))
            if g == k:
                # Subtract twice the common path length, summed over targets.
                d -= 2 * sum(m // sizes[k, t] for t in range(1, min(i, j)+1))
            row.append(d)
        Q.append(row)
    n = 2 * (b**h - 1) // (b-1) + (u+v) * b**(h-1)
    assert sum(c[3] for c in cells) == n
    assert all(cells[i][3]*Q[i][j] == cells[j][3]*Q[j][i]
               for i in range(len(Q)) for j in range(i))
    return Q

def step(Q, x):
    y = [sum(a*z for a, z in zip(row, x)) for row in Q]
    ratios = [Fraction(a, z) for a, z in zip(y, x)]
    return y, min(ratios), max(ratios)

def separator(lo, hi):
    den = 1
    while True:
        num = (lo * den).__floor__() + 1
        if Fraction(num, den) < hi:
            return Fraction(num, den)
        den *= 10

def compare(p, detail):
    C, T = [quotient(*p, c) for c in (True, False)]
    x, y = [1]*len(C), [1]*len(T)
    for k in range(100):
        xx, lc, uc = step(C, x)
        yy, lt, ut = step(T, y)
        if ut < lc:
            s = separator(ut, lc)
            print("COUNTEREXAMPLE (b,h,u,v):", p, "rho(T) <", s, "< rho(C)")
            print("Q_T =", T, "Q_C =", C)
            print("positive witnesses T,C:", y, x)
            print("min(s*y-Q_T*y), min(Q_C*x-s*x):",
                  min(s*z-w for z,w in zip(y,yy)),
                  min(w-s*z for z,w in zip(x,xx)), flush=True)
            return -1
        if uc < lt and (not detail or max(uc-lc,ut-lt) < Fraction(1,10000)):
            if detail:
                s = separator(uc, lt)
                print(p, "C,T enclosing intervals (endpoints /10000):",
                      [(a.__floor__(), z.__ceil__()) for a,z in
                       [(10000*lc,10000*uc), (10000*lt,10000*ut)]],
                      "rho(C) <", s, "< rho(T); witnesses Q^k*1, k =", k)
            return 1
        x, y = xx, yy
    print("UNRESOLVED:", p)
    return 0

def pairs(b):
    return sorted({(b-1,s) for s in range(2,b)} |
                  {(q,q) for q in range(b//2+1,b)})

def run():
    totals = {}
    samples = {(64,2,63,2), (4,2,3,2), (5,2,3,3), (4,3,3,2),
               (16,8,15,15), (10**6,2,10**6-1,10**6-1)}
    plan = [(b,2,pairs(b)) for b in [64,*range(4,64)]]
    for b in [128,1024,10**6]:
        plan.append((b,2,[(b-1,2),(b-1,b//2),(b//2+1,b//2+1),(b-1,b-1)]))
    for h in [3,4,8]:
        for b in [3,4,5,8,16,32]:
            plan.append((b,h,pairs(b)))
    for b,h,uv in plan:
        for u,v in uv:
            p = b,h,u,v
            sign = compare(p, p in samples)
            totals[h,sign] = totals.get((h,sign),0) + 1
            if sign < 0:
                return
    print("Exact counts by (h, sign of rho(T)-rho(C)):", sorted(totals.items()))

run()
```
