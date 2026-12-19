```python
from pathlib import Path
import sys
from time import monotonic

work = Path("/home/runner/work/_temp/w/packing-cert-kyvlhqv7")
sys.path.insert(0, str(work))
from experiment import Case, run

jobs = [((9,), "past"), ((10,), "past"), ((10,), "root")]
jobs += [((a, total-a), "pair")
         for total in (12, 14, 16)
         for a in range(3, total//2 + 1, 2)]

for lengths, mode in jobs:
    print("DOMAIN", lengths, mode, Case(lengths, mode).count(), flush=True)

start = monotonic()
for lengths, mode in jobs:
    remaining = 255 - (monotonic() - start)
    if remaining < 5:
        print("DEFERRED from", lengths, mode, flush=True)
        break
    print("TEST", lengths, mode, flush=True)
    status = run(lengths, mode, seconds=min(22, remaining))
    if status == "survivor":
        break
```
