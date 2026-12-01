```python
import sys
sys.path.insert(0,"./dual_chow_few_p88d")
from dc import *
best=[]
for r in range(5,15):
 for q in (2,7,101,1009):
  for k in sorted({1,2,3,7,r,2*r,q,max(1,q//3),3*q,q*q,q*q*q}):
   # only subsets of size <=r-1 from generic points matter
   c={}
   base=pg(r,q)
   for i,n in sub(base).items():
    for j in range(min(k,r-1-ranks[i])+1):
     v=direct(i,boolean(j)); c[v]=c.get(v,0)+n*comb(k,j)
   t=node(c); z=quality(t)
   best.append((z,r,q,k))
print(sorted(best)[:18])
for k in (0,1,2,3,10,101):
 r,q=6,101;c={}
 for i,n in sub(pg(r,q)).items():
  for j in range(min(k,r-1-ranks[i])+1):
   v=direct(i,boolean(j));c[v]=c.get(v,0)+n*comb(k,j)
 t=node(c);print(k,[round(x/gamma(t)[0],6) for x in gamma(t)])
```
