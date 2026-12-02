```python
from decimal import Decimal as D, getcontext
from time import monotonic
import mpmath as mp

# Self-contained: no files from earlier runs are needed.
start = monotonic()
prec, N, depth = 180, 152, 32
getcontext().prec = prec
X, lo, hi, h = 52, -20, 24, D("0.125")
with mp.workdps(prec + 20):
    a, b = [D(mp.nstr(mp.airyai(X, derivative=i), prec + 8)) for i in (0, 1)]

def jet(s, a, b):
    q, v = [a, b], []
    for i in range(N + 1):
        w = 2 * sum((q[r]*q[i-r] for r in range((i+1)//2)), D(0))
        if i % 2 == 0:
            w += q[i//2]**2
        v.append(w)
        if i + 2 <= N:
            cubic = sum((q[r]*v[i-r] for r in range(i+1)), D(0))
            q.append((s*q[i] + (q[i-1] if i else 0) + 2*cubic)
                     / ((i+1)*(i+2)))
    return q, v

def log_second(z):
    g = []
    for i in range(len(z)-1):
        cross = sum((z[r]*g[i-r] for r in range(1, i+1)), D(0))
        g.append(((i+1)*z[i+1] - cross)/z[0])
    return [(i+1)*g[i+1] for i in range(len(g)-1)]

rows = [[] for _ in range(depth+1)]
s = D(X)
while s >= lo:
    q, v = jet(s, a, b)
    if s <= hi:
        U = b*b - s*v[0] - v[0]**2
        assert U > 0, (s, U)
        # f = F U, (log F)' = U, U' = -q^2.
        z = [U] + [-v[i]/(i+1) for i in range(2*depth+4)]
        g = log_second(z)
        B = [v[i] - g[i] for i in range(len(g))]
        B0, prev = B[0], B[0]
        for j in range(depth+1):
            val = B[0]
            rows[j].append((s, val, B[1], val/B0, abs(val-prev)/B0))
            if val <= 0 or j == depth:
                break
            prev = val
            g = log_second(B)
            B = [B[i] - g[i]/(1 << (j+1)) for i in range(len(g))]
    if s == lo:
        break
    # Horner evaluation of q and q' at the next Taylor center.
    a, b = q[-1], D(0)
    for c in reversed(q[:-1]):
        b = a - h*b
        a = c - h*a
    s -= h

print("site-depth pairs:", sum(map(len, rows)))
for j, row in enumerate(rows):
    bad = [(s, val) for s, val, _, _, _ in row if val <= 0]
    if bad:
        print("first nonpositive depth:", j, "sites:", len(bad),
              "worst (s,B):", min(bad, key=lambda x:x[1]))
        break
else:
    print("all sampled C_j strictly positive through depth 32")

for j in (0, 1, 2, 4, 8, 16, 24, 32):
    row = rows[j]
    if row:
        s, val, _, _, _ = min(row, key=lambda x:x[1])
        sr, _, _, r, _ = min(row, key=lambda x:x[3])
        sd, _, der, _, _ = max(row, key=lambda x:x[2])
        sc, _, _, _, chg = max(row, key=lambda x:x[4])
        print(f"j={j} sites={len(row)} min(C_j/2^j)={val:.20g} at {s}; "
              f"min(B_j/B_0)={r:.16g} at {sr}; max B'_j={der:.12g} at {sd}; "
              f"max |B_j-B_prev|/B_0={chg:.12g} at {sc}")
for s, val, _, r, _ in rows[32]:
    if s in (-20, -10, -4, -2, 0, 4, 12, 24):
        print(f"B32({s})={val:.28g} B32/B0={r:.14g}")
print(f"elapsed={monotonic()-start:.1f}s")
```
