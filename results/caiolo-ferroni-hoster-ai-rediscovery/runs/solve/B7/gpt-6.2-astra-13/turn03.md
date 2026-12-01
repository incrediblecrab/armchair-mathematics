```python
import os, sys
from pathlib import Path
print(os.getcwd(), list(Path(".").glob("cfh*")))
sys.path.insert(0, os.getcwd())
from cfh_search import *
print([(r,H[pg(r,1)],H[pg(r,5)]) for r in range(2,9)])
print("U(3,4) gamma:", H[unif(3,4)])
```
