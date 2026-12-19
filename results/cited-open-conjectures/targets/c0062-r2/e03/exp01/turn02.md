```python
from pathlib import Path
import sys, gzip, json
from itertools import accumulate

root = Path("/tmp/macdonald-layers-bld2yv54")
sys.path.insert(0, str(root))
import layers as L

for n in (9, 10, 11):
    L.run(root, n)
    if n == 9:
        with gzip.open(root / "A9.json.gz", "rt") as f:
            P, data = json.load(f)
        for j, h, terms in data:
            if P[j] not in ([5,3,1], [4,3,2]) or P[h] != [3,2,2,1,1]:
                continue
            B = max(b for a,b,c in terms)
            amin, M = min(a for a,b,c in terms), max(a for a,b,c in terms)
            i = (amin + M)//2
            print("pair", P[j], P[h], "q-layers", (amin,M), "B", B,
                  "nonzero numerator terms", len(terms), flush=True)
            for k in (2,3,11,B+3):
                p = L.quot(terms,k,n)
                support = [d for d,c in enumerate(p) if c]
                print(" k", k, "support endpoints", (support[0],support[-1]),
                      "boundary degrees", (k*i-1,k*i,k*i+1),
                      "coefficients", p[k*i-1:k*i+2], flush=True)
            vals = [L.quot(terms,k,n)[k*i] for k in range(B+3,B+3+n)]
            print(" exact Newton coefficients for d =", i, "* k, base k =", B+3,
                  list(L.firsts(vals)), flush=True)
```
