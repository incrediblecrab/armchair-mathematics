```python
import sys
from time import monotonic
sys.path.insert(0, "/tmp/square_split_mus1vbu2")
from splitrun import scan

for s, even in ((7, False), (7, True), (8, False), (8, True)):
    start = monotonic()
    scan(s, even, progress=True)
    print("seconds", s, "even" if even else "odd", round(monotonic()-start, 2), flush=True)
```
