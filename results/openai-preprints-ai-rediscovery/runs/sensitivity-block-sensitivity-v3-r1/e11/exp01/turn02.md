```python
from s4_pair_orbit import *
import time
def runs(a,ps,R,limit=2800):
    rem=[]; dead=[]; skipped=[]
    for p in ps:
        ch=chart(a,p,R)
        if len(ch[0])>limit:
            rem.append(p); skipped.append(p); continue
        A,b,bd=matrices(ch)
        res=linprog(np.zeros(A.shape[1]),A_ub=A,b_ub=b,bounds=bd,method='highs',
                    options={'time_limit':4.})
        if res.status==2: dead.append(p)
        else:
            rem.append(p)
            if res.status!=0: skipped.append(p)
    return rem,dead,skipped
for a in [3,2,1]:
    ps=allpr(a)
    for R in [3,4,5,6,8,12]:
        ps,d,sk=runs(a,ps,R)
        print(a,R,'remaining',len(ps),'unchecked',len(sk),flush=True)
    print(ps,flush=True)
```
