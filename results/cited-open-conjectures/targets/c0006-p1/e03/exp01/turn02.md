```python
from pathlib import Path
from runpy import run_path
from itertools import combinations
from math import comb

# Recount the 25-vertex lower certificate in the original linear order.
V = range(1, 26)
blue = {(i, j) for i, j in combinations(V, 2) if j - i < 4}
blue.difference_update({(3, 5), (3, 6), (22, 25)})
blue.update({(1, 25), (2, 6), (3, 25)})
mc = sum((t[0], t[-1]) not in blue and
         all(edge not in blue for edge in zip(t, t[1:]))
         for t in combinations(V, 7))
ap = sum(all(edge in blue for edge in ((a, e), (b, e), (b, d), (c, d)))
         for a, b, c, d, e in combinations(V, 5))
print("N=25: blue edges", len(blue), "tuples tested", (comb(25, 7), comb(25, 5)),
      "copy counts (red MC7, blue AP5)", (mc, ap), flush=True)
assert (mc, ap) == (0, 0)

run_path(str(Path("/tmp/mc7-ap5-ovdscf0y/experiment.py")))["run"](2)
```
