```python
from pathlib import Path
import sys
print("Search module available:", Path("cfh_search.py").is_file(), flush=True)
sys.path.insert(0,str(Path.cwd()))
from cfh_search import *
print("U(3,4), partitions, Boolean:",Unif(3,4).gamma(),Part(5).gamma(),Unif(5,5).gamma(), flush=True)
best=(2,None); count=0
for R in [5,6,7,8,9]:
    for s in range(2,R+1):
        for q in [2,5,31,1009]:
            for n in sorted(set([1,2,4,8,32,max(1,q**(s//2)),q**s])):
                if s+n<R:continue
                M=PG(s,q).prod(Unif(min(n,R),n),R)
                g=M.gamma(); sc=score(g); count+=1
                if sc<best[0]: best=(sc,(R,s,q,n,g))
                if sc<0:
                    print("candidate",best);raise SystemExit
print("searched",count,"closest",best)
```
