```python
import os,sys
print(os.getcwd(),sys.path,os.listdir('.'))
sys.path.insert(0,os.getcwd())
from geom import *
for T in [pg(5,1),pg(5,2),tr(pg(8,3),5),dow(5,3),aff(5,3),cone(aff(4,3),3)]:
 print(T,H(T),gam(H(T)),rat(gam(H(T))))
```
