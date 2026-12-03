```python
from pathlib import Path
from importlib.util import find_spec
from ctypes.util import find_library

candidates = [
    str(p) for p in Path(".").glob("**/*")
    if p.is_file() and len(p.parts) <= 3
    and (any(w in p.name.lower() for w in ("lis", "row", "toda", "gessel", "301"))
         or p.suffix.lower() in {".npz", ".npy", ".json", ".pkl", ".gz", ".sage"})
]
print("Candidate exact-row files:", sorted(candidates)[:80])
print("Arithmetic backends:", {k: find_spec(k) is not None for k in ("flint", "gmpy2")}, "libgmp:", find_library("gmp"))

pairs = [(m, n) for n in range(45, 301) for m in range(2, n - 8)]
print("Pairs:", len(pairs), "interior coefficients:", sum(m+n-3 for m,n in pairs))
# At d=m+n-1, one factor contributes its unique top term and
# the other its next term, whose coefficient in P_t is (t-1)^2.
edge = [(m-2)**2 + n**2 - (m-1)**2 - (n-1)**2 for m,n in pairs]
print("Exact upper-adjacent differences: min, max, positive, zero:",
      min(edge), max(edge), sum(v > 0 for v in edge), edge.count(0))
```
