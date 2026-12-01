```python
from pathlib import Path
import sys
sys.path.insert(0,str(Path.cwd()))
p=Path("dc_search.py")
print("search code available:", p.is_file())
if p.is_file():
    from dc_search import *
    for A in (U(3,4),prod(U(2,9),U(3,7)),PG(7,2),trunc(PG(10,3),8)):
        h=calc(A); g=gamma(h); print("h",h,"gamma",g,"root separation",score(g))
```
