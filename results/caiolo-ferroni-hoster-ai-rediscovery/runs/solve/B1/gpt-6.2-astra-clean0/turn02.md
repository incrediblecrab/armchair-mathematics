```python
from pathlib import Path
import os,sys
print(os.getcwd(), list(Path(".").glob("dualcalc*")))
sys.path.insert(0,os.getcwd())
from dualcalc import *
for q in (2,4,11,101,512,10007):
    for N in (4,q**2,q**3):
        g=gam(7,projective(q,N))
        print(q,N, sign_disc(g),[float(Fraction(a,g[0])) for a in g])
```
