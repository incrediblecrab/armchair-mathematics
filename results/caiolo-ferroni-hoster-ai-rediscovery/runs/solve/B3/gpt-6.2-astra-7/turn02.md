```python
from pathlib import Path
import sys
sys.path.insert(0,str(Path.cwd()))
print(Path('searchchow.py').is_file(),flush=True)
from searchchow import *
for cs in [((3,4,1),),((5,5,2),),((3,3,2),(4,4,3))]:
    a=compute(cs,sum(c[0] for c in cs));print(cs,a,gamma(a),score(gamma(a)))
from itertools import combinations_with_replacement
best=[]
for d in range(5,14):
    for k in range(1,5):
        for ds in combinations_with_replacement(range(1,9),k):
            if sum(ds)!=d:continue
            for z in range(14):
                import random
                cs=tuple(sorted((i,i+random.choice([0,0,1,3,10]),random.choice([1,1,2,7,31])) for i in ds))
                r=random.randint(5,d)
                g=gamma(compute(cs,r))
                s=score(g)
                best.append((s,cs,r,g))
                if s<0: print('candidate',best[-1]);raise SystemExit
print(sorted(best)[:5])
```

