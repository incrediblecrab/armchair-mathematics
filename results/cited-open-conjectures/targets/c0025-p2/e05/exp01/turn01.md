```python
from fractions import Fraction as F
from math import gcd
from pathlib import Path
from shutil import which
from importlib.util import find_spec

G = 4**6 * (4**6 - 1) * (4**2 - 1)
assert G == 416 * 604800
mass = sum(F(sum(gcd(k, n) == 1 for k in range(n)), normalizer)
           for n, normalizer in [(13, 78), (21, 126)])
lower = mass + F(4 - 2, 15)
print("order, torus subtotal, gap, order-15 lower bound, certified minimum count:",
      G, mass, F(89, 325) - mass, lower, G * lower)

print("local tools:", {x: which(x) for x in ("gap", "sage", "magma")})
print("local modules:", {x: bool(find_spec(x)) for x in
                         ("libgap", "sage", "numba", "igraph", "pynauty")})
for p in (Path.cwd(), Path("/usr/share/gap/pkg"), Path("/usr/local/share/gap/pkg")):
    if p.is_dir():
        print("relevant local data:", str(p),
              sorted(x.name for x in p.iterdir()
                     if any(s in x.name.lower() for s in
                            ("atlas", "ctbl", "g2", "j2", "gap", "primgrp"))))
```
