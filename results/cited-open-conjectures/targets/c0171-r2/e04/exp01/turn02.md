```python
from pathlib import Path
from time import monotonic
from shutil import which
import runpy

engine = Path("/tmp/randic-kernel-crbdrdcg/search.py")
print("Local accelerators:", {x: which(x) for x in ("geng", "nauty-geng", "g++")}, flush=True)
start = monotonic()
runpy.run_path(str(engine))["run"](13)
print("Elapsed seconds:", round(monotonic() - start, 2))
```
