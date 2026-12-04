```python
from collections import Counter
import numpy as np

def parts3(n):
    for c in range(n // 3 + 1):
        for b in range(c, (n - c) // 2 + 1):
            yield n - b - c, b, c

def pieri(rows, m):
    t, s, r, a, b, c = (m * rows).T
    strips = [(i, j, m-i-j) for i in range(m+1) for j in range(m-i+1)]
    out = np.zeros(len(rows), dtype=np.int64)
    for i, j, k in strips:
        x, y, z = a-i, b-j, c-k
        first = (x >= b) & (y >= c) & (z >= 0)
        for h, l, n in strips:
            A, B, C = x-h, y-l, z-n
            valid = first & (A >= y) & (B >= z) & (C >= 0)
            hi = np.minimum(np.minimum(t, B), 2*t-B)
            lo = np.maximum(np.maximum(s, C), 2*t-A)
            out += valid * np.maximum(0, hi-lo+1)
    return out

def lr_direct(row, m):
    t, s, r, *mu = map(int, row)
    lam = (t+r+2-s, r+2, 2, 1, 0)
    nu = tuple(x+y for x, y in zip(lam, (t,t,r,1,1)))
    cells = [(i,j) for i in range(5) for j in range(m*nu[i], m*lam[i], -1)]
    target = [m*x for x in mu]
    used, tab = [0]*3, {}
    def visit(p):
        if p == len(cells):
            return 1
        i,j = cells[p]
        total = 0
        for v in range(3):
            if used[v] == target[v] or (v and used[v] == used[v-1]):
                continue
            if tab.get((i-1,j), -1) >= v or tab.get((i,j+1), 3) < v:
                continue
            tab[i,j] = v
            used[v] += 1
            total += visit(p+1)
            used[v] -= 1
            del tab[i,j]
        return total
    return visit(0)

controls = np.array([(3,2,1,6,2,1), (2,1,3,4,3,2)], dtype=np.int64)
for row in controls:
    seq = [int(pieri(row[None,:], m)[0]) for m in range(6)]
    direct = [lr_direct(row, m) for m in (1,2)]
    assert seq[1:3] == direct
    print("control (t,s,r,a,b,c)", row.tolist(), "F(0..5)", seq, "direct LR(1,2)", direct)

rows = np.array([(t,s,r,*mu) for t in range(2,17) for s in range(1,t)
                 for r in range(1,13) for mu in parts3(2*t+r+2)], dtype=np.int64)
surv = rows[pieri(rows,1) == 3]
print("box 2<=t<=16, 1<=s<t, 1<=r<=12; includes c=0:",
      "tested", len(rows), "F(1)=3", len(surv))
values = np.column_stack([pieri(surv,m) for m in range(6)])
hist = Counter(map(tuple, values.tolist()))
for seq, n in sorted(hist.items()):
    sample = surv[np.flatnonzero(np.all(values == seq, axis=1))[0]]
    print("F(0..5)", seq, "count", n, "first (t,s,r,a,b,c)", sample.tolist())
```
