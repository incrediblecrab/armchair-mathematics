```python
from math import comb, gcd
from functools import reduce
from itertools import combinations

def layer(k,s,a,d):
    # A[18]=1, A[0]=0, A[1]=3a, A[17]=3(s-a).
    # The signed moment is 6d/32.
    c=10*a+s-3-d
    q=(0,3*a,3*c-39*a,16-3*s-3*c+39*a,3*(s-a)-13,1)
    return sum(u*comb(13,k-j) for j,u in enumerate(q) if 0<=k-j<=13)

bad=[(s,a,10*a-c+s-3) for s in range(3,7) for a in range(s+1)
     for c in range(12*s-24) if abs(10*a-c+s-3)>2]
removed={k:{i for i,t in enumerate(bad) if layer(k,*t)<0} for k in range(3,16)}
def certificate(target):
    for r in range(1,14):
        for ks in combinations(removed,r):
            if target<=set.union(*(removed[k] for k in ks)):
                return ks
for side in [-1,1,0]:
    target={i for i,t in enumerate(bad) if side==0 or side*t[2]>2}
    ks=certificate(target)
    print("direction",side,"layers needed",ks)
    for k in ks:
        b=layer(k,0,0,0)
        row=[b,layer(k,1,0,0)-b,layer(k,0,1,0)-b,layer(k,0,0,1)-b]
        g=reduce(gcd,row)
        print(k,"coefficients on (1,s,a,d):",[x//g for x in row],"common factor",g)
```
