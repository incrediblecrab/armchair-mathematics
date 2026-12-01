```python
import os, sys
from pathlib import Path
sys.path.insert(0, os.getcwd())
print("Saved module available:", Path("dchsearch.py").is_file(), flush=True)
from dchsearch import *

print("U(3,4)",U(3,4).H(),"B6",U(6,6).H(),flush=True)
random.seed(7601)
def block(r):
 t=random.randrange(4)
 if t<=1:
    n=r+random.choice([0,1,3,11,100,10**5])
    return U(r,n),('U',r,n)
 q=random.choice([2,3,11,101]);return PG(r,q,t==3),('AG' if t==3 else 'PG',r,q)
ct=0
for it in range(1100):
 r=random.randint(2,10); P,tag=block(r)
 for t in range(random.randint(1,4)):
    s=random.randint(1,8)
    if (s+1)*len(P.r)>300:break
    Q,tg=block(s);P=P.times(Q)
    k=random.randint(max(2,(s+r)//2),s+r)
    P=P.trunc(k);tag=(tag,tg,'trunc',k);r=k
 if r<5:continue
 h=P.H();ct+=1
 if screen(h):
    print("CANDIDATE",tag,h,gamma(h));break
else: print("No numerical hit among",ct,"random products / iterated truncations")
```

