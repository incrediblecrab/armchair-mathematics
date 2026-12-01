```python
from pathlib import Path
import os,sys
print(os.getcwd(),Path("cfh_search_math.py").exists())
sys.path.insert(0,str(Path.cwd()))
from cfh_search_math import *
for z in [U(3,4),part(4), PG(6,5),AG(6,4),trunc(prod(PG(4,5),U(4,21)),6)]:
    g=gam(z)
    print(z, g, exactrr(g))
```
