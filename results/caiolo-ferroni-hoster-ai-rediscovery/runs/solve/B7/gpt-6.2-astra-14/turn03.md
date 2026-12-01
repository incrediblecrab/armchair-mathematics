```python
import sys, os
sys.path.insert(0,"/tmp/dualchow_zsbkcw90")
from chowsearch import *
for r in (5,6,7,9,13):
    for q in (2,11,101,1009):
        g=gamma(hpoly(PG(r,q)))
        print(r,q,[round(float(Fraction(a*q**i,g[0])),3) for i,a in enumerate(g)],round(score(g),4))
```

