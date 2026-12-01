```python
from math import comb
from fractions import Fraction
import sympy as s
t=s.symbols('t')
# Test the signed negative zeta polynomial for the full affine Klein example.
Z=[0,1,981796552261343,28747469795558806,898967215589248050]
z=s.interpolate(list(enumerate(Z)),t).expand()
D=z.subs(t,-t)
print("24Z",s.expand(24*z))
print("D1234", [D.subs(t,i) for i in range(1,5)])
print("shifted defect coefficients",
      s.Poly(s.expand((D**2-D.subs(t,t-1)*D.subs(t,t+1)).subs(t,t+1)),t).all_coeffs())
# For the rank-8 direct square, compute the exact dual gamma using flag f.
from itertools import product
q=97;m=(q*q+1)//2
N1=q**4;N2=q**3*(q**3+q*q+q+1);N3=q*q*(q*q+1)*(q*q+q+1)
b=m*q*q*(q*q+1);d=N1*comb(m,2)+comb(m,3);l=N1*m+comb(m,2)
A=[1,N1+m,N2+l,q*N2+2*l,N3+d,q*q*N3+b+3*d,(q*q+q)*N3+q*q*b+3*d,q*(q*q+q)*N3+2*q*q*b+6*d]
def flags(X):
 T=[i+1 for i in range(7) if X>>i&1]
 v=0
 for inc in product(*(range(y-x+1) for x,y in zip([0]+T,T))):
  a=b=i=j=0
  for x,y in zip(inc,T):
   a+=x;b=y-a
   if 0<a<4:i|=1<<(a-1)
   if 0<b<4:j|=1<<(b-1)
  if a<=4 and b<=4:v+=A[i]*A[j]
 return v
h=[flags(i) for i in range(128)]
for i in range(7):
 for m in range(128):
  if m>>i&1:h[m]-=h[m^(1<<i)]
g=[sum(h[127^m] for m in range(64) if m.bit_count()==k and not m&(m<<1)) for k in range(4)]
print("gamma",g)
p=sum(v*t**i for i,v in enumerate(g))
print("signs",[(w,s.sign(p.subs(t,w))) for w in (-1000,-100,-10,-1,s.Rational(-1,10),s.Rational(-1,100),0)])
```
