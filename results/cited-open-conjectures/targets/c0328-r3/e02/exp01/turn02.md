```python
from pathlib import Path
from itertools import accumulate
import os
import re

# Check for a primary-source file missed by the first, shallow lookup.
root = Path.cwd()
candidates = []
if root not in (Path(root.anchor), Path.home()):
    for folder, dirs, names in os.walk(root, followlinks=False):
        dirs[:] = [n for n in dirs if not n.startswith(".") and
                   n not in {"node_modules", "__pycache__", "venv"}]
        for name in names:
            if re.search(r"zanello|bergeron|p2[._-]?17|positivity.problem", name, re.I):
                candidates.append(str((Path(folder) / name).relative_to(root)))
print("Primary-source filename candidates:", candidates)

# Test whether the KOH formula explicitly attributed to [12, Lemma 4]
# in the supplied text certifies every parity and endpoint. Write the
# rectangles as (p*x,y) and (p,x*y); no assumption p*x <= y is needed.
def slopes(r, s, K):
    v = [1] + [0]*K
    for i in range(2, r+1):
        for k in range(i, K+1):
            v[k] += v[k-i]
    for i in range(1, r+1):
        for k in range(K, s+i-1, -1):
            v[k] -= v[k-s-i]
    return v

def add_interval(diff, lo, hi):
    hi = min(hi, len(diff)-2)
    if lo <= hi:
        diff[lo] += 1
        diff[hi+1] -= 1

for p in (2, 3):
    rectangles = ranks = ties = odd_areas = center_ties = 0
    for x in range(2, 21):
        for y in range(p+1, 61):
            d = x*y
            K = p*d//2
            big = slopes(p*x, y, K)
            small = slopes(p, d, K)

            # The partition (p^x) of p*x gives this exact common tail.
            shift = p*(p-1)*x
            tail = [0]*shift + slopes(p, x*(y-2*(p-1)), K-shift)
            demand = [0]*(K+2)
            supply = [0]*(K+2)
            for t in range(x):
                if p == 2:
                    # (2^t,1^(2x-2t)) starts at 2t with coefficient 1.
                    add_interval(demand, 2*t, 2*t)
                    add_interval(supply, 2*t, 2*t)
                else:
                    # Iterating KOH for G(3,d) leaves exactly this demand.
                    add_interval(demand, 6*t, 6*t)
                    add_interval(demand, 6*t+2, d+2*t)
                    # (3^t,1^(3x-3t)) supplies the singleton.
                    add_interval(supply, 6*t, 6*t)
                    for u in range(1, x-t+1):
                        # (3^t,2^u,1^v), v=3x-3t-2u>0, starts at h.
                        # Its last two q-integer factors have degrees B,C.
                        # Through h+B, (1-q) cancels the last denominator
                        # without its numerator entering, since C >= B.
                        h = 6*t+2*u
                        B = (t+u)*y-4*t-2*u
                        C = (3*x-2*t-u)*y-4*t-2*u
                        assert C >= B >= 2 and h+B == (t+u)*y+2*t
                        add_interval(supply, h, h+B)
            need = list(accumulate(demand))[:K+1]
            have = list(accumulate(supply))[:K+1]
            for k in range(K+1):
                assert small[k] == tail[k]+need[k], (p,x,y,k,"demand")
                assert big[k] >= tail[k]+have[k], (p,x,y,k,"supply")
                assert have[k] >= need[k], (p,x,y,k,"interval coverage")
                if k and big[k] == small[k]:
                    ties += 1
                    center_ties += k == K
            rectangles += 1
            ranks += K
            odd_areas += p*d % 2
    print(f"a={p}: {rectangles=} {ranks=} {odd_areas=} {ties=} {center_ties=}; "
          "exact demand, supply lower bound, and rank coverage all passed")
```
