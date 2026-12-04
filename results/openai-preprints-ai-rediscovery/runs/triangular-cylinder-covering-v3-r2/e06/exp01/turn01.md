```python
from itertools import combinations, product
from math import gcd, sqrt, pi
from collections import Counter

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def ray(a):
    d=gcd(*a)
    if not d: return None
    d*=1 if next(x for x in a if x)>0 else -1
    return tuple(x//d for x in a)
def stats(V):
    N=[cross(a,b) for a,b in combinations(V,2)]
    rays={ray(cross(a,b)) for a,b in combinations(N,2)}-{None}
    values=[(4*sum(abs(dot(u,n)) for n in N),dot(u,u),u) for u in rays]
    k,d,u=min(values,key=lambda v:v[0]**2/v[1])
    S=sum(sqrt(dot(v,v)) for v in V)
    return k,d,u,pi*(S/3)**2*sqrt(d)/k,Counter((k,d) for k,d,u in values)
A=[(1,0,0),(0,1,0),(0,0,1)]
D=[(1,y,z) for y,z in product((-1,1),repeat=2)]
F=[v for v in product((-1,0,1),repeat=3) if v.count(0)==1 and ray(v)==v]
for name,V in [('regular four',D),('six face diagonals',F),('axes and body diagonals',A+D),('axes and face diagonals',A+F)]:
    print(name,stats(V))
```

