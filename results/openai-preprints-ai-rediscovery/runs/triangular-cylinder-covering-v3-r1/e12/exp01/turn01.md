```python
import numpy as np, scipy
from importlib.util import find_spec
from fractions import Fraction as F

# In barycentric order A,B,C,D a mixed direction has derivative d.
# In matching (i,j)|(k,l), t'=d[k]+d[l]. Horizontal directions are omitted.
def slopes(d, match):
    i,j,k,l=match
    t=d[k]+d[l]
    return None if t==0 else ((d[j]-d[i])/(2*t),(d[l]-d[k])/(2*t))
def deriv(p,q):
    return (-F(1,2)-p,-F(1,2)+p,F(1,2)-q,F(1,2)+q)
def orient(a,b):
    return a[0]*b[1]-a[1]*b[0]
def screen(menu):
    ds=[(-F(1),F(1),F(0),F(0)),(F(0),F(0),-F(1),F(1))]+[deriv(p,q) for p,q in menu]
    for m in ((0,1,2,3),(0,2,1,3),(0,3,1,2)):
        ps=[v for d in ds if (v:=slopes(d,m)) is not None]
        surrounds=all(min(orient(a,b) for b in ps)<0<max(orient(a,b) for b in ps) for a in ps if a!=(0,0)) and any(orient(a,b) for a in ps for b in ps)
        print(m, [tuple(map(str,p)) for p in ps],bool(surrounds))
h=F(1,2)
screen([(h+F(1,8),h-F(1,8)),(-h,-h),(-h,h)])
print(scipy.__version__, {m:find_spec(m) is not None for m in ('shapely','highspy','ortools','pulp','pysat')})
```
