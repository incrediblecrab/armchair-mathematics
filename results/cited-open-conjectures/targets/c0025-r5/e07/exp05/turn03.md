```python
from pathlib import Path
from time import monotonic
import pickle
import q24field as q
import numpy as np

start = monotonic()
L, A = {}, {}
for m in range(1, 5):
    with np.load(f"q24cat{m}.npz") as f:
        L[m], A[m] = list(f["L"]), list(f["A"])

# These centralizers follow directly from the defining equations:
# a binary isometry commuting with J is precisely a unitary map.
general_central = q.central
def central(a):
    s, h = a.s, a.h
    if np.array_equal(h, s.V):
        return (q.uorder(s.m), False) if a.field else (2*q.gorder(s.m), True)
    if np.array_equal(h, s.J) or np.array_equal(h, s.V ^ s.J):
        return q.uorder(s.m), False
    return general_central(a)
q.central = central

for anti, cats, tag in [(False, L, "L"), (True, A, "A")]:
    cats[5] = q.catalog(5, anti, cats)
    np.save(f"q24{tag}5.npy", cats[5])
    print("seconds through", tag, round(monotonic()-start, 2), flush=True)

for m in (3, 4, 5):
    rows = q.fuse(m, L[m] + (A[m] if not m%2 else []))
    Path(f"q24rows{m}.pkl").write_bytes(pickle.dumps(rows))
    S = sum(q.Fraction(1, c) for _, _, c in rows)
    print("m, |G|, degree, D:", m, q.gorder(m),
          q.gorder(m)//(q.uorder(m)*(1+(m%2==0))), (1-S)*q.gorder(m),
          flush=True)
print("total seconds", round(monotonic()-start, 2))
```
