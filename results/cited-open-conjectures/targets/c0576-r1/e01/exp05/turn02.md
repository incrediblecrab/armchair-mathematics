```python
from fractions import Fraction as F
from itertools import combinations
import sympy as S

# Normalize a=1. Bound the cubic hyperplane cost by its maximum
# at a vertex of a rational outer polytope in (b1,b2,bk).
def vertices(rows):
    def cross(x,y):
        return (x[1]*y[2]-x[2]*y[1],x[2]*y[0]-x[0]*y[2],x[0]*y[1]-x[1]*y[0])
    def dot(x,y):
        return sum(a*b for a,b in zip(x,y))
    out=set()
    for (x,r),(y,s),(z,t) in combinations(rows,3):
        A,B,C=cross(y,z),cross(z,x),cross(x,y)
        d=dot(x,A)
        if not d: continue
        v=tuple(F(r*a+s*b+t*c,d) for a,b,c in zip(A,B,C))
        if all(dot(n,v)<=h for n,h in rows): out.add(v)
    return out

for q in (2,3,4,5):
    k,m=q+1,q*q+q+1
    N=k*m
    rows=[((-1,0,0),0),((0,-1,0),0),((0,0,-1),0),
          ((m-1,0,1),1),((0,m,0),2),((0,0,k),1),
          ((0,m*q,m),2*q+1),((q*q-1,k,0),1),((2*q,1,0),1)]
    def H(v):
        b,t,z=v
        return N*(m-1)*b**3+F(N*q,2)*t**3+m*z**3
    vs=vertices(rows)
    h,arg=max((H(v),v) for v in vs)
    # c>=2: 6 times the cost of one marked line is at most
    # 3 c(c-1)[(a-1)-(2q+1)c].  c=0,1 has zero cost.
    # c/a <= 1/k^2; x^2(1-(2q+1)x) increases up to this endpoint.
    x=F(1,k*k)
    line=3*N*x*x*(1-(2*q+1)*x)
    print("q,vertices,maxH,arg,line,H+line:",q,len(vs),h,arg,line,h+line,
          "strict gap?",h+line<1)
    if q==2 and h+line>=1:
        extra=[((19,0,0),3),((14,0,7),5),((11,8,0),3),((12,6,1),3)]
        vs=vertices(rows+extra)
        h,arg=max((H(v),v) for v in vs)
        print("with additional necessary rows:",h,arg,"sum",h+line)
    # Check whether even fewer constraints suffice.
    for ix in ((3,4,5),(3,4,5,6),(3,4,5,7),(3,4,5,6,7)):
        vv=vertices(rows[:3]+[rows[i] for i in ix])
        print(" row indices",ix,"maxH+line",max(map(H,vv))+line)

# For large q the simple separated maxima of each term should suffice.
u=S.symbols("u", nonnegative=True)
q=u+5
m=q*q+q+1
k=q+1
gap=1-(m/(q*q*k)+4*k*q/m**2+4*m/k**3)
num,den=S.fraction(S.factor(gap))
print("large-q coarse gap numerator in q-5:",S.Poly(num,u).all_coeffs(),
      "denominator:",den)
```
