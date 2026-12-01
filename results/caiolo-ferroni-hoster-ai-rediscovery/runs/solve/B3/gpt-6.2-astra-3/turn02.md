```python
from pathlib import Path
import os,sys
print(os.getcwd(),Path("cfh_engine.py").exists())
exec(Path("cfh_engine.py").read_text())
for q in (1,2,17,257):
    for typ,a in [('PG',pg(5,q)),('plus1',trunc(prod(pg(5,q),pg(1,1)),5)),('twoplanes',trunc(prod(pg(3,q),pg(3,q)),5))]:
        print(q,typ,polys(a)[0],disc(a))
```
