```python
from pathlib import Path
import sys, time
p = Path("two_marks_gromaep6").resolve()
sys.path.insert(0,str(p))
from experiment import sweep
tic=time.monotonic()
for r in [(0,0,1,7,23),(0,1,3,11,37)]:
    hit=sweep(r,range(12,-1,-1))
    print("elapsed", round(time.monotonic()-tic,2), flush=True)
    if hit:
        print("JUMP",hit,flush=True)
        break
```
