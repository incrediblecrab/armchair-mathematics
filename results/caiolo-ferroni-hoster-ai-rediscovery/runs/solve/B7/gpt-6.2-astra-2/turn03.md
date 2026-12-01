```python
import os, sys
from pathlib import Path
print("cwd:", os.getcwd(), "script:", __file__, "module present:", Path("cfh_search_algebra.py").is_file())
sys.path.insert(0, os.getcwd())
if Path("cfh_search_algebra.py").is_file():
    from cfh_search_algebra import *
    for t in [B(6), U(3,4), PG(6,3), AG(6,3), D(PG(3,4),U(3,7))]:
        print(t, alg(t)[1])
    for q in (2,3,7,31,257):
        for r in range(5,42):
            for t in (PG(r,q),AG(r,q)):
                h=alg(t)[1]
                if suspect(h): print("candidate",t,h, flush=True); break
            else: continue
            break
        else: print("scanned PG/AG",q)
```

