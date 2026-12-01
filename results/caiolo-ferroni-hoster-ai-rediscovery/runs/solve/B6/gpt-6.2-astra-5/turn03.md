```python
from pathlib import Path
import os,sys
print(os.getcwd(), list(Path('.').glob('*.py')))
if Path('cfh_search.py').exists():
    exec(Path('cfh_search.py').read_text())
    best=(1,None)
    for r in [5,6,7,9,11]:
        for q in [2,13,101]:
            for s in [2,3,r-2,r]:
                for t in [max(2,r-s),r]:
                    if s+t<r: continue
                    A=pg(s,q)
                    for desc,B in [('pg',pg(t,q)),('ag',ag(t,q)),('bool',un(t,t)),('uniform',un(t,q**2+t)),('bigpg',pg(t,q*q))]:
                        g=gamma(mul(A,B,r))
                        b=margin(g)
                        if b<best[0]: best=(b,(r,q,s,t,desc,g))
                        if b<0: print('candidate',best); raise SystemExit
    print('closest:',best)
```
