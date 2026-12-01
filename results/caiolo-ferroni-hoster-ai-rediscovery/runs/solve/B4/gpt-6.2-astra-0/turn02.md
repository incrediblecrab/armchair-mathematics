```python
from pathlib import Path
import os
print('duals.py persists:',Path('duals.py').is_file(),flush=True)
if Path('duals.py').is_file():
 exec(Path('duals.py').read_text())
 for r in (5,8,12,16,24):
  for name,h in [('partition',partition(r)),('PG2',pg(r,2)),('PG7',pg(r,7))]:
   g=gamma(h)
   print(r,name,round(score(h),7),[round(g[i]**2/(g[i-1]*g[i+1]),2) for i in range(1,len(g)-1)][:8])
```
