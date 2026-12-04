```python
from pathlib import Path
import runpy
from time import monotonic

mod = Path("/tmp/disk_fan_census_z67q96xd/census.py")
D = runpy.run_path(str(mod))
census = D["census"]
start = monotonic()
print("b i path_lengths | rooted cores path_orbits marking_cases verified_witnesses maxcover seconds", flush=True)

def row(b, i, lengths):
    t = monotonic()
    vals = census(b, i, lengths)
    print(b, i, ",".join(map(str,lengths)), "|", *vals, round(monotonic()-t,2), flush=True)

# First extend the priority census. Then fill the missing lengths at smaller
# orders, including spanning paths that omit just the closing cycle edge.
for b in range(10,5,-1):
    row(b,10-b,list(range(4,b-1)))
for n in range(3,11):
    for b in range(n,2,-1):
        if monotonic()-start > 215:
            print("Stopped between rows.", flush=True)
            raise SystemExit
        row(b,n-b,[ell for ell in range(2,b+1) if not 4<=ell<=b-2])
```
