```python
from pathlib import Path
src2=r'''
@cache
def twomu(q,d,p,n,r):
    if r==0:return 1
    return (-1)**(r+1)*sum((-1)**(a+b)*gb(d,a,q)*gb(n,b,p)*q**comb(a,2)*p**comb(b,2) for a in range(min(d,r-1)+1) for b in range(min(n,r-1-a)+1))
@cache
def twoh(q,d,p,n,r):
    if r==0:return (1,)
    H=[twomu(q,d,p,n,r)]*r
    for a in range(min(d,r-2)+1):
        for b in range(min(n,r-2-a)+1):
            if a+b==0:continue
            c=gb(d,a,q)*gb(n,b,p)*twomu(q,d-a,p,n-b,r-a-b)
            for i,v in enumerate(twoh(q,a,p,b,a+b)):
                for j in range(1,r-a-b):
                    H[i+j]+=c*v
    return tuple(H)
'''
with Path('dual_search_lib.py').open('a') as f:f.write(src2)
from dual_search_lib import *
for r in range(5,15):
    count=0
    for q,p in [(2,2),(5,3),(101,2),(101,11),(101,101),(10007,101)]:
        for d in range(2,r+2):
            for e in range(max(2,r-d),r+1):
                H=twoh(q,d,p,e,r)
                count+=1
                if bad(H):print('HIT',q,d,p,e,r,H);raise SystemExit
    print(r,count,flush=True)
```

