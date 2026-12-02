```python
from pathlib import Path
import runpy
from time import monotonic

corner = runpy.run_path(str(Path("corner_kernel_kabhv344") / "corner.py"))
for w in (8, 9, 10):
    start = monotonic()
    corner["sweep"](w)
    print("seconds", w, round(monotonic() - start, 2), flush=True)
```
