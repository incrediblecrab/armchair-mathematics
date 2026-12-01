```python
from pathlib import Path
import sys
sys.path.insert(0,str(Path.cwd()))
print(Path.cwd(),list(Path.cwd().glob("*.py")))
from matsearch import *
for q in (2,4,16):
    for M in (P(5,q),A(5,q),trunc(P(7,q),5),plus(P(4,q),U(3,8),5)):
        g=gamma(M)
        print(M,g,quality(g))
```
