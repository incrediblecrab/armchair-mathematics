```python
from pathlib import Path
import os,sys
print(os.getcwd(),Path("mat.py").exists(),sys.path[:3])
if Path("mat.py").exists():
    exec(Path("mat.py").read_text())
    for r in [5,7,9,13,17]:
        for name,p in [('B',geom(r)),('PG2',geom(r,2)),('AG3',affine(r,3)),('PG101',geom(r,101)),('U',uniform(r,2*r))]:
            g=gamma(H(p)); m=rmetric(g)
            roots=sorted(abs(x) for x in np.roots([float(v/g[0]) for v in g[::-1]]))
            print(r,name,round(m,4),[float('%.3g'%v) for v in roots])
``` 

