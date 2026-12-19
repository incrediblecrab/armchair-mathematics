```python
from itertools import combinations
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd, isqrt
from fractions import Fraction as F
import json, os, shutil

@lru_cache(None)
def squarepart(n):
    s, p = 1, 2
    while p*p <= n:
        while n % (p*p) == 0:
            s *= p
            n //= p*p
        p += 1
    return s

def add(P,Q,u,v):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z:
        if y==-w: return None
        m=F(3*x*x-2*(u+v)*x+u*v,2*y)
    else:
        m=F(w-y,z-x)
    h=m*m+u+v-x-z
    return h,m*(x-h)-y

# For S=(0,i,j,k), X=(-ijk)/t+jk, Y=(-ijk)y/t^2.
# The images of the three other branch points are 0,jk-ik,jk-ij.
# Divide X,Y by s^2,s^3 to remove common square scaling.
def model(i,j,k):
    a,b=k*(j-i),j*(k-i)
    s=squarepart(gcd(a,b))
    return (a//(s*s),b//(s*s)),(F(j*k,s*s),F(-i*j*k,s**3))

def inf_order(P,u,v):
    # Mazur with full rational 2-torsion: possible point orders 1,2,3,4,6,8.
    Q=P
    for n in range(2,9):
        Q=add(P,Q,u,v)
        if Q is None: return n
        if Q[0].denominator!=1: return 0  # Lutz-Nagell (integral monic model)
    return 0

def cr(i,j,k):
    z=F(j*(k-i),k*(j-i))
    return min(z,1/z,1-z,1/(1-z),z/(z-1),(z-1)/z)

records=[]
groups=defaultdict(list)
exceptional=defaultdict(list)
orders=Counter()
crs=defaultdict(set)
for i,j,k in combinations(range(1,57),3):
    key,P=model(i,j,k)
    o=inf_order(P,*key)
    groups[key].append((i,j,k))
    crs[cr(i,j,k)].add(key)
    orders[o]+=57-k
    if o: exceptional[key].append((i,j,k))
    records.append((i,j,k,*key,o))
assert sum(orders.values())==57*56*55*54//24
with open('mob57_models.json','w') as f: json.dump(records,f,separators=(',',':'))
print("Compiler:",shutil.which("g++"),"cwd",os.getcwd())
print("four-sets / anchored four-sets / cross-ratios / rational-isomorphism classes:",
      sum(orders.values()),len(records),len(crs),len(groups))
print("cross-ratios split into multiple twists:",sum(len(x)>1 for x in crs.values()))
print("placements by order of point above infinity (0=infinite):",sorted(orders.items()))
print("torsion-at-infinity classes / anchored shapes:",len(exceptional),sum(map(len,exceptional.values())))
print("20 most frequent torsion-at-infinity classes: (u,v), anchored reps, placements, example")
for key,ls in sorted(exceptional.items(),key=lambda z:-sum(57-k for i,j,k in z[1]))[:20]:
    print(key,len(ls),sum(57-k for i,j,k in ls),ls[0])
print("20 most frequent classes overall: (u,v), placements, example")
for key,ls in sorted(groups.items(),key=lambda z:-sum(57-k for i,j,k in z[1]))[:20]:
    print(key,sum(57-k for i,j,k in ls),ls[0])
```
