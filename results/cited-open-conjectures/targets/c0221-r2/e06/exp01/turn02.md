```python
from pathlib import Path
import json, time
from gharm_gt_exp1 import P, shapes, raw, block, piv

out = Path("gharm_gt_screen_v1.json")
results = json.loads(out.read_text()) if out.exists() else {}
start = time.monotonic()
for N in (9, 12, 15, 18):
    fresh = []
    for L in shapes(N):
        key = ",".join(map(str, L))
        if key in results:
            continue
        S, C = raw(L, P)
        pair = []
        for sg in (1, -1):
            A, B, rows, O = block(S, C, sg, P)
            I, J, det = piv(A)
            R = len(J)
            rk12 = [len(piv((A + q*B) % P)[1]) for q in (1, 2)] if R < len(O) else []
            pair.append(dict(sign=sg, n=len(O), rows=len(rows), r=R, det=det, rk12=rk12))
            if R < len(O):
                fresh.append((L, sg, len(O), R, rk12))
        results[key] = pair
        out.write_text(json.dumps(results))
        if time.monotonic() - start > 240:
            break
    done = sum(",".join(map(str,L)) in results for L in shapes(N))
    print("N, shapes done/total, fresh positive-nullity screens, elapsed:",
          N, (done,len(shapes(N))), fresh, round(time.monotonic()-start,2), flush=True)
    if time.monotonic()-start > 240:
        break
```
