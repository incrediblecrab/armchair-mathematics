```python
from collections import Counter, deque
from math import comb
from fractions import Fraction
import sympy as sp

M, S = 32, 32  # 1 <= m <= M, 1 <= n-2m <= S
C = [[comb(i, j) for j in range(i + 1)] for i in range(M + S + 1)]

def transitions(m, q, t):  # q = n-m
    rows = []
    for j in range(m + 1):
        row = [0] * (m + 1)
        adds = [(b, C[j][b] * C[q-j][t-b])
                for b in range(max(0, t-q+j), min(j, t) + 1)]
        for a in range(max(0, t-j), min(m-j, t) + 1):
            w = C[m-j][a] * C[j][t-a]
            for b, v in adds:
                row[j+a-b] += w*v
        assert sum(row) == C[m][t]*C[q][t]
        rows.append(row)
    return rows

def analyze(n, m, t):
    q = n-m
    T = transitions(m, q, t)
    # The first step reaches only the opposite-sign state j=t.
    L = min(m, 2*t, n-2*t)
    assert [h for h, z in enumerate(T[t]) if z] == list(range(L+1))
    if L < m:
        # Both endpoints have graph depth 2. Compare their counts back to depth 1.
        assert T[1][t] == C[m][t]*C[q][t]*t*(n-2*t)//(m*q)
        assert T[L][t] == comb(L, min(t, m-t))**2
    adj = [[h for h, z in enumerate(row) if z] for row in T]
    depth = {(0, 0): 0}
    queue = deque(depth)
    while queue:
        p, j = queue.popleft()
        for h in adj[j]:
            y = (1-p, h)
            if y not in depth:
                depth[y] = depth[p, j] + 1
                queue.append(y)
    if len(depth) != 2*(m+1):
        return "disconnected", None, None
    d = max(depth.values())
    if (n, m, t) in [(9, 4, 1), (10, 4, 4)]:
        print("sample (n,m,t), d, L, c2(j=1), c2(j=L):",
              (n, m, t), d, L, T[1][t], T[L][t])
    if d < 5:
        return "small diameter", d, None
    shells = {}
    regular = True
    for (p, j), i in depth.items():
        row = [0] * (d+1)
        for h in adj[j]:
            row[depth[1-p, h]] += T[j][h]
        if i in shells and shells[i] != row:
            regular = False
        shells[i] = row
    if not regular:
        return "not distance-regular", d, (L < m and T[1][t] != T[L][t])
    B = sp.Matrix([shells[i] for i in range(d+1)])
    roots = B.charpoly().as_poly().ground_roots()
    assert len(roots) == d+1  # Johnson eigenvalues and their negatives are integers
    theta = sorted(roots, reverse=True)[1]
    v, = (B - theta*sp.eye(d+1)).nullspace()
    u = [Fraction(x/v[0]) for x in v]
    R = {i: i*i*(1-u[1])/(1-u[i]) for i in range(d//2+1, d+1)}
    print("survivor (n,m,t), B, theta1, u, R, maximizers:",
          (n,m,t), B.tolist(), theta, u, R, [i for i in R if R[i] == max(R.values())])
    return "distance-regular survivor", d, None

counts, diameters, witnesses = Counter(), Counter(), Counter()
for m in range(1, M+1):
    for s in range(1, S+1):
        for t in range(1, m+1):
            if s == 1 and t == m:
                continue
            status, d, witness = analyze(2*m+s, m, t)
            counts[status] += 1
            diameters[d] += 1
            if witness is not None:
                witnesses[witness] += 1
print("total:", sum(counts.values()), "outcomes:", dict(counts))
print("diameters:", sorted(diameters.items(), key=lambda item: item[0] or 0))
print("depth-2 witness among rejected d>=5 cases:", dict(witnesses))
```
