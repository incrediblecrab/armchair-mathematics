```python
from pathlib import Path
import json
from collections import Counter
import numpy as np

work = Path("/tmp/egz-ten-pairs-gkkdkefn")
cores = {int(d): u for d, u in json.loads((work / "cores.json").read_text()).items()}
src = '''
import numpy as np
from functools import lru_cache

@lru_cache(None)
def tables(d):
    n = 3**d
    a = np.arange(n, dtype=np.int16)
    add = np.zeros((n,n), dtype=np.int16)
    neg = np.zeros(n, dtype=np.int16)
    for i in range(d):
        p = 3**i
        v = (a//p)%3
        add += ((v[:,None]+v)%3)*p
        neg += ((-v)%3)*p
    return add, neg

def layers(U, d, copies):
    add, neg = tables(d)
    R = np.zeros((len(U)*copies+1, len(neg)), dtype=bool)
    R[0,0] = True
    for i,g in enumerate(U*copies):
        R[1:i+2] |= R[:i+1, add[neg[g]]]
    return R
'''
(work / "layers.py").write_text(src)
exec(src)

rank7 = {}
for d in range(4,8):
    add, neg = tables(d)
    sizes = []
    left = Counter()
    for i,U in enumerate(cores[d]):
        R = layers(U,d,2)
        assert not R[15,0]
        H = ~R
        sizes.append(tuple(int(H[j].sum()) for j in range(10,16)))
        if d != 7:
            continue
        hs = np.flatnonzero(H[14])
        left[0] += len(hs)
        for j in (4,3,2,1):
            xs = np.flatnonzero(H[15-j])
            counts = H[14-j, add[np.ix_(hs,xs)]].sum(axis=1)
            hs = hs[counts >= max(10-j,j+1)]
            left[j] += len(hs)
        if len(hs):
            rank7[i] = hs.tolist()
    print("dimension", d, "holes in R10 through R15: min",
          np.min(sizes, axis=0).tolist(), "max", np.max(sizes, axis=0).tolist(),
          "individual full-layer counts", (np.array(sizes)==0).sum(axis=0).tolist())
    if d == 7:
        print("rank seven (core,h) after j=0,4,3,2,1:",
              [left[j] for j in (0,4,3,2,1)], "cores remaining:", len(rank7),
              "per-core h count histogram:", sorted(Counter(map(len,rank7.values())).items()))
(work/"rank7h.json").write_text(json.dumps(rank7))
```
