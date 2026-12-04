```python
from itertools import product, combinations
from math import gcd, sqrt, pi
from fractions import Fraction as Q

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def ray(v):
    g=gcd(*v)
    if not g:return None
    if next(x for x in v if x)<0:g=-g
    return tuple(x//g for x in v)
A=[(1,0,0),(0,1,0),(0,0,1)]
F=[v for v in product((-1,0,1),repeat=3) if v.count(0)==1 and ray(v)==v]
D=[(1,y,z) for y,z in product((-1,1),repeat=2)]
V=A+F+D
N=[(i,j,cross(V[i],V[j])) for i,j in combinations(range(len(V)),2)]
rays={ray(cross(n,m)) for (_,_,n),(_,_,m) in combinations(N,2)}-{None}
reps=sorted({tuple(sorted(map(abs,u),reverse=True)) for u in rays})
def typ(i):return 0 if i<3 else 1 if i<9 else 2
pairs=[(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)]
def coeff(u):
    return tuple(4*sum(abs(dot(u,n)) for i,j,n in N if (typ(i),typ(j))==p) for p in pairs)
print("ray, squared length, coefficients AA AF AD FF FD DD")
table=[]
for u in reps:
    C=coeff(u); d=dot(u,u); table.append((u,d,C))
    print(u,d,C)
def scores(a,f,b):
    w=(a*a,a*f,a*b,f*f,f*b,b*b)
    vals=[(dot(w,C),d,u) for u,d,C in table]
    k,d,u=min(vals,key=lambda z:Q(z[0]**2,z[1]))
    S=3*a+6*sqrt(2)*f+4*sqrt(3)*b
    return pi*(S/3)**2*sqrt(d)/k,k,d,u
for w in [(1,1,1),(2,1,1),(2,2,1),(1,2,1)]:
    print(w,scores(*w))
print("best small integers",min((scores(a,f,b), (a,f,b)) for a,f,b in product(range(1,9),repeat=3)))
```
