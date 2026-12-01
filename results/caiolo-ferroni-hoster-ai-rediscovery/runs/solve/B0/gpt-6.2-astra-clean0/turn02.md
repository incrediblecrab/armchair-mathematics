```python
from pathlib import Path
import os,sys
print(os.getcwd(),Path("dualsearch.py").is_file(),flush=True)
sys.path.insert(0,os.getcwd())
from dualsearch import *
for r in (3,5,8,12):
    for n,q in [(r,2),(r+2,3),(r+8,17)]:
        check(('truncPG',r,n,q),tgeom(r,n,q))
    for q in (2,3,5,11,101):
        check(('affine',r,q),affine(r,q))
print('U34:',chow(unif(3,4)))
```
