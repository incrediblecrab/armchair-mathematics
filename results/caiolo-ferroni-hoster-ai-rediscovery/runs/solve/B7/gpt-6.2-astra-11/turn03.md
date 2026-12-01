```python
from pathlib import Path
import sys
print("cwd:",Path.cwd(), "local module:",Path("cfh_search_math.py").is_file())
if Path("cfh_search_math.py").is_file():
    sys.path.insert(0,str(Path.cwd()))
    from cfh_search_math import *
    print(list(truncpolys((rows('U',3,4),))))
    print([(k,g) for k,h,g in truncpolys((rows('P',8,2),))])
```
