```python
from fractions import Fraction as F
from itertools import combinations
import sympy as S

# Look for a short certificate valid for unbounded integral heights.
# Scale a to 1 in the polyhedral step. Variables are b=b1, t=b2, z=bk.
def dot(x,y):
    return sum(i*j for i,j in zip(x,y))
def cross(x,y):
    return (x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0])
def vertices(rows):
    out=set()
    for (x,r),(y,s),(z,t) in combinations(rows,3):
        A,B,C=cross(y,z),cross(z,x),cross(x,y)
        d=dot(x,A)
        if d:
            v=tuple(F(r*i+s*j+t*k,d) for i,j,k in zip(A,B,C))
            if all(dot(n,v)<=h for n,h in rows): out.add(v)
    return sorted(out)

# q=2. First three upper bounds follow from a core line, the empty flag,
# and a core point respectively. Test extra rows with short flag derivations.
rows=[((-1,0,0),0),((0,-1,0),0),((0,0,-1),0),
      ((6,0,1),1),((0,7,0),2),((0,0,3),1)]
extra=[((0,14,7),5),   # empty: 2(u+2v)+(3u+v)=5(u+v)
       ((19,0,0),3),   # exterior singleton
       ((11,8,0),3),   # exterior singleton
       ((4,1,0),1),    # two exterior elements
       ((3,3,0),1),    # exterior singleton
       ((14,0,7),5)]   # empty: 2(u+2v)+(3u+v)=5(u+v)
def H(v): return dot((126,21,7),tuple(x**3 for x in v))
line=F(28,81)
for n in range(len(extra)+1):
    good=[]
    for ix in combinations(range(len(extra)),n):
        vs=vertices(rows+[extra[i] for i in ix])
        hm,arg=max((H(v),v) for v in vs)
        if hm+line<1:
            good.append((ix,hm+line,hm,arg,len(vs)))
    if good:
        print("short q=2 certificates (extra indices,total,H,arg,vertex count):",good)
        ix,total,hm,arg,nv=good[0]
        print("first certificate vertex table:",[(v,H(v)) for v in vertices(rows+[extra[i] for i in ix])])
        break

# For q>=3, t<=2/m, z<=1/k, (m-1)b+z<=1 alone bound H.
# Convexity reduces the b,z cost to (1/(m-1),0) and (1/k^2,1/k).
u=S.symbols('u',nonnegative=True)
q=u+3
m,k=q*q+q+1,q+1
line=3*m*q*q/k**5
for h in (m/(q*q*k),m*(2*q+1)/k**4):
    total=line+4*k*q/m**2+h
    num,den=S.fraction(S.factor(1-total))
    coeff=S.Poly(num,u).all_coeffs()
    print("q>=3: total at 3",S.factor(total.subs(u,0)),"gap numerator",coeff,"den",den)
    assert min(coeff)>0

# Retain the finite-a factors rather than discarding them:
# j<=a/2 gives (1-1/j)(1-2/j) <= (1-2/a)(1-4/a) for j>=2.
# c<=a/k^2 gives (1-1/c) <= 1-6/a for c>=2.
x=S.symbols('x')  # x=1/a in (0,1/4]
f=(1-x)*(1-2*x)*(1-3*x)
print("hyper factor margin",S.factor(f-(1-2*x)*(1-4*x)))
print("line factor margin",S.factor(f-(1-6*x)))
# With S0=(m-1)b+qt+z >= (m+3q)c, h=m+q,
# 6*cost <= 3*c*(c-1)*(a-(2*q+1)*c) for integral c>=2.
# The resulting normalized line bound maximizes x^2*(1-(2q+1)*x)
# on 0<=x<=1/k^2 at the right endpoint:
print("monotonicity numerator, q>=2:",S.expand((2*k*k-3*(2*q+1)).subs(u,u-1)))
```
