```python
from math import comb
from fractions import Fraction
from sympy.polys.rings import ring
from sympy import ZZ, symbols, factor, diff

R,q,s = ring("q,s",ZZ)
F = s**3*(s+1)*(s**2+s+1)
Y = q+q**2
# A,B,C are 120 times the unshifted Gamma coefficients from the recursion.
A = F*((s-1)*(s**3+4*s**2+s-11)+5*(s-1)*(s+3)*Y+20*q**3)
B = (F*((s-1)*(26*s**3+104*s**2+101*s-61)+10*(13*s**2+26*s-9)*Y)
     +120*s*(3*s**5+6*s**4+6*s**3+5*s**2+s+1)*q**3)
C = (F*(43*s**4+129*s**3+61*s**2-136*s+143)
     +5*s*(43*s**7+172*s**6+281*s**5+261*s**4+132*s**3+119*s**2+72*s+72)*Y
     +40*s*(s**2+s+1)*(11*s**3+11*s**2+6)*q**3)
def ev(p,x,y):
    return sum(c*x**i*y**j for (i,j),c in p.items())
assert [ev(p,2,2) for p in (A,B,C)] == [120*n for n in (455,13259,23435)]
assert [ev(p,64,8) for p in (A,B,C)] == [120*n for n in (19201457472,385465056448,526248888896)]

# q = z*s^2 exposes the competing leading monomials.
z = symbols("z",positive=True)
def leading(p):
    d = max(2*i+j for i,j in p)
    return d, sum(int(c)*z**i for (i,j),c in p.items() if 2*i+j==d)
tops = [leading(p) for p in (A,B,C)]
assert len(set(d for d,_ in tops))==1
a,b,c = [l for _,l in tops]
L = factor(4*a*c/b**2)
print("limiting ratio", L, "derivative", factor(diff(L,z)),
      "at z=71/52:", L.subs(z,Fraction(71,52)),flush=True)

# If E>=0 then 1616*4*A*C <= (202*A+8*C)^2 <= (21*B)^2.
E = 21*B-202*A-8*C
D = 441*B**2-6464*A*C
assert D == E*(21*B+202*A+8*C)+(202*A-8*C)**2
print("E by q powers, scaled as in A,B,C:",
      [str(factor(sum(int(c)*symbols("S")**j for (i,j),c in E.items() if i==k)))
       for k in range(4)],flush=True)

# Bounds (l,h) represent [l,h], or [l,infinity) if h=None.
# Substitute x=(l+h*u)/(1+u) on a bounded interval and clear the denominator.
def box(p,X,Y):
    dq = max(i for i,j in p)
    ds = max(j for i,j in p)
    def basis(x,bound,d):
        l,h = bound
        if h is None:
            return [(l+x)**i for i in range(d+1)]
        return [(l+h*x)**i*(1+x)**(d-i) for i in range(d+1)]
    f,g = basis(q,X,dq),basis(s,Y,ds)
    return sum((c*f[i]*g[j] for (i,j),c in p.items()),R.zero)

def certificate(X,Y,depth=0):
    for name,p in [('E',E),('D',D)]:
        h = box(p,X,Y)
        if min(h.values())>0 and h.get((0,0),0)>0:
            print("positive coefficient certificate", X,Y,name,
                  "nonzero terms",len(h),"constant",h[(0,0)],flush=True)
            return
    if depth>=6:
        print("UNCERTIFIED",X,Y,flush=True)
        return
    split_x = (depth%2==0)
    l,r = X if split_x else Y
    if r is not None and r-l<=1:
        split_x = not split_x
        l,r = X if split_x else Y
    if r is not None and r-l<=1:
        print("UNCERTIFIED",X,Y,flush=True)
        return
    m = 2*l if r is None else (l+r)//2
    for Z in [(l,m),(m,r)]:
        certificate(Z if split_x else X,Y if split_x else Z,depth+1)

for X,Y in [((3,None),(2,None)),((2,3),(4,None)),((2,3),(2,4))]:
    certificate(X,Y)
```
