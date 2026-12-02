```python
from pathlib import Path
import sys
from time import monotonic

work = Path("lis_tw_jzhaonjp").resolve()
sys.path.insert(0, str(work))
from tw import D, grid, log_second

# Move the Airy initialization from 38 to 52, raise precision from 124 to
# 180 digits, halve the spacing, and check both tails further out.
start = monotonic()
rows = [[] for _ in range(33)]
for s, q, v, U, logF in grid(52, D(-20), D(".125"), 180, 152):
    if s > 24:
        continue
    assert U > 0, (s, U)
    z = [U] + [-v[i]/(i+1) for i in range(68)]
    g = log_second(z)
    B = [v[i]-g[i] for i in range(len(g))]
    B0 = B[0]
    prev = None
    for j in range(33):
        b = B[0]
        rows[j].append((s, b, B[1], b/B0, abs(b-prev)/B0 if j else D(0)))
        if b <= 0 or j == 32:
            break
        prev = b
        g = log_second(B)
        B = [B[i]-g[i]/(1 << (j+1)) for i in range(len(g))]

for j, row in enumerate(rows):
    if not row:
        continue
    bad = [(s,b) for s,b,_,_,_ in row if b <= 0]
    if bad:
        print("first nonpositive depth", j, "sites", len(bad),
              "worst (s,B)", min(bad, key=lambda x:x[1]))
        break
else:
    print("all positive:", sum(map(len,rows)), "site-depth pairs")
for j in (0,1,2,4,8,16,24,32):
    row = rows[j]
    if not row:
        continue
    s,b,_,_,_ = min(row, key=lambda x:x[1])
    sr,_,_,r,_ = min(row, key=lambda x:x[3])
    sd,_,der,_,_ = max(row, key=lambda x:x[2])
    sc,_,_,_,chg = max(row, key=lambda x:x[4])
    print(f"j={j} count={len(row)} minB={b:.19g} at {s}; "
          f"min(B/B0)={r:.16g} at {sr}; "
          f"max B'={der:.12g} at {sd}; max |B_j-B_prev|/B0={chg:.10g} at {sc}")
for s,b,der,r,_ in rows[32]:
    if s in (D(-20),D(-10),D(-4),D(-2),D(0),D(4),D(12),D(24)):
        print(f"B32({s})={b:.28g} B32/B0={r:.14g}")
print(f"elapsed={monotonic()-start:.1f}s")
```
