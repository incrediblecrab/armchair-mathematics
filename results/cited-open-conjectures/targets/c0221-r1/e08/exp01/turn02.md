```python
from pathlib import Path
from collections import Counter
import json, importlib.util
root = Path("/tmp/g44_flags_o34674du")
zs = [json.loads(s) for s in (root/"results.jsonl").read_text().splitlines()]
for t in (2,3,4):
    print("t =", t, "; blocks with nonzero sampled corank (shape, rows, columns, rank):")
    for _,a,n,m,r,*_ in (z for z in zs if z[0]==t and z[2]>z[4]):
        print(tuple(x for x in a if x), n, m, r)
    for label,group in [("third part >= 2",[z for z in zs if z[0]==t and z[1][2]>=2]),
                        ("all",[z for z in zs if z[0]==t])]:
        print(label, "blocks / targets / sources / corank:",
              len(group), *(sum(z[i] for z in group) for i in [2,3]),
              sum(z[2]-z[4] for z in group))
print("exact arithmetic libraries:", {k:importlib.util.find_spec(k) is not None
                                      for k in ("flint","gmpy2","sympy")})
```
