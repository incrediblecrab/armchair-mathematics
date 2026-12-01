```python
from pathlib import Path
import sys
sys.path.insert(0, str(Path.cwd()))
print("Library present:", Path("searchlib.py").is_file(), flush=True)
from searchlib import *

for f in [uniform(3,4), braid(6), mul(uniform(2,7),PG(3,2))]:
    g=gamma(f)
    print(rank(f),g,lift(g,rank(f)-1),rootscore(g))

best=(1,None)
for r in range(5,13):
    for typ, parameters, fun in [
        ("uniform",[r,r+1,2*r,10*r,1000],uniform),
        ("projective",[2,3,7,31],PG), ("affine",[2,5,31],aff),
        ("braid",[0],lambda r,q:braid(r))]:
        for q in parameters:
            f=fun(r,q)
            for k in range(5,r+1):
                g=gamma(trunc(f,k))
                score=rootscore(g)
                if score<best[0]: best=score,(typ,r,q,k,g)
print("Smallest root-separation score:",best)
```
