```python
import os, sys
from pathlib import Path
print("cwd", os.getcwd(), "files", os.listdir("."), "script", __file__)
sys.path.insert(0, os.getcwd())
p=Path("cfh_search.py")
if p.is_file():
    from cfh_search import *
    print("U(3,4)",gamma(U(3,4)))
    for r in (5,8,11):
        for name,a in [("PG2",PG(r,2)),("AG3",AG(r,3)),("uniform",U(r,2*r))]:
            g=gamma(a)
            print(name,r,g,nonreal(g))
    print("counterexample test",nonreal((4,19,23)))
```
