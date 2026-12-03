```python
from pathlib import Path
from functools import cache
import re
import subprocess

@cache
def partitions(w, n):
    if w == n == 0:
        return 1
    if n <= 0 or w < n:
        return 0
    return partitions(w-1, n-1) + partitions(w-n, n)

exe = Path("/tmp/lx24_9240p0fu/scan")
if exe.is_file():
    run = subprocess.run([str(exe), "69"], stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, text=True, timeout=285)
    print(run.stdout, flush=True)
    run.check_returncode()
    rows = [(int(n), int(t), int(u)) for n, t, u in re.findall(
        r"length (\d+) total (\d+) unresolved (\d+) histogram", run.stdout)]
    assert [(n,t) for n,t,u in rows] == [(n, partitions(69,n)) for n in range(3,70,5)]
    print("All requested partitions visited:", sum(t for n,t,u in rows))
    print("Still needing precision above 5^27:", sum(u for n,t,u in rows))
else:
    print("Prior temporary worker did not persist; rebuild from source next run.")
```
