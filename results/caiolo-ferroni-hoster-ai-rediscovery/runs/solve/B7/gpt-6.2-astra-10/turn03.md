```python
from pathlib import Path
import sys, os
print(os.getcwd(),Path('dualsearch.py').exists())
sys.path.insert(0,os.getcwd())
from dualsearch import *
for A in [uni(3,4),pg(3,2),prod(uni(2,7),pg(3,3))]:
    h,f=polys(A);print(h,gamma(h),f)
import random
rng=random.Random(63263)
for i in range(500):
    r,s,t=[rng.randint(2,6) for _ in range(3)]
    def geom(d):
        return rng.choice((uni(d,d+rng.randrange(1,10**rng.randint(1,5))),pg(d,rng.choice((2,3,7,101)))))
    A=prod(geom(r),geom(s))
    A=prod(trunc(A,rng.randint(2,r+s)),geom(t))
    A=trunc(A,rng.randint(4,max(4,A[-1][0])))
    h,_=polys(A)
    if isbad(gamma(h)):print('HIT',i,A,h);break
else: print('no hit in 500 heterogeneous products/truncations')
```

