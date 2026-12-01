```python
from pathlib import Path
import sys
sys.path.insert(0,str(Path.cwd()))
print("Helper persisted:",Path("cfhsearch.py").exists())
if Path("cfhsearch.py").exists():
    import cfhsearch as c
    for tag,i in [('U34',c.uni(3,4)),('PG',c.pg(6,5)),('AG',c.ag(6,5))]:
        print(tag,c.fh(i)[1],c.gamma(c.fh(i)[1]))
    for R in [5,7,9,12]:
        print("rank",R,[(q,round(c.quality(c.gamma(c.fh(c.pg(R,q))[1])),4)) for q in [1,2,7,101,10009]])
```
