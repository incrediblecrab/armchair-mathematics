```python
from pathlib import Path
import sys
sys.path.insert(0,str(Path.cwd()))
print("module present:",Path("dcsearch.py").is_file())
import dcsearch as d
from math import comb
best={}
for r in range(5,16):
    for n in [r,r+1,r+3,r*2]:
        for q in [1,2,3,7,17,101]:
            for aff in ([False,True] if q>1 else [False]):
                h=d.spaces(r,n,q,aff)
                try: t,roots=d.test(h)
                except (OverflowError, ZeroDivisionError):continue
                if r not in best or t<best[r][0]:best[r]=t,(n,q,aff)
                if t<0: print("candidate",r,n,q,aff,h,d.gamma(h));raise SystemExit
print(best)
```
