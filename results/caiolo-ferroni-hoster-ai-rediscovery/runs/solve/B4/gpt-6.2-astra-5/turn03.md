```python
from pathlib import Path
import sys, os
print(os.getcwd(),sys.path[:4],[p.name for p in Path.cwd().glob("dual*.py")],flush=True)
sys.path.insert(0,str(Path.cwd()))
from dualfam import *
for fs in [(('PG',2,3),('PG',1,3)),(('U',12,6),), (('PG',101,5),('AG',31,4))]:
    assert tuple(trH(fs)[-1])==prH(tuple(sorted(fs)))
import random,time
random.seed(9);start=time.time()
for i in range(1200):
    fs=[]
    for j in range(random.randint(2,3)):
        t=random.choice(['PG','AG','U'])
        n=random.randint(2,6)
        q=random.choice([2,3,7,23,127,997,65537]) if t!='U' else n+random.choice([1,3,12,100,10000])
        fs.append((t,q,n))
    if not check(fs) or time.time()-start>120:break
print(i,round(time.time()-start,1),prH.cache_info())
```
