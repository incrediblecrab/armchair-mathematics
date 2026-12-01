```python
from pathlib import Path
import sys, os
print(os.getcwd(),Path("dcmsearch.py").exists())
sys.path.insert(0,str(Path.cwd()))
from dcmsearch import *
for A in (U(3,4),U(8,8),PG(7,3),PG(5,2).times(U(4,8)).trunc(8)):
    h=A.calc();g=gamma(h);print(h,g,lincheck(g),real(g))
```
