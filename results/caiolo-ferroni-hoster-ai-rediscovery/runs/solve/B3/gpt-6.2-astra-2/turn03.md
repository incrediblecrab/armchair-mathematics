```python
from pathlib import Path
import sys
p=Path.cwd()
print(p, [x.name for x in p.iterdir()])
sys.path.insert(0,str(p))
if (p/"search_dual.py").exists():
    from search_dual import *
    best={}
    for r in range(5,11):
        for a in range(2,r+1):
            for b in sorted({r-a,r-a+1,r-2,r,r+3}-{0,1}):
                for t1,t2 in product([('p',2),('p',7),('p',101),('a',3)], [('p',1),('p',3),('p',101),('u',30),('u',3000)]):
                    sp=tuple(sorted(((t1,a),(t2,b))))
                    h=polys(sp,r)[1]
                    s=score(h)
                    if r not in best or s<best[r][0]: best[r]=(s,sp)
                    if s<0: print('candidate',r,sp,h);raise SystemExit
    print(best)
```
