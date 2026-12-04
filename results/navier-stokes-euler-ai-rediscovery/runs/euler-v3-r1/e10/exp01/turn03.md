```python
import sympy as s
m,f,h,d,g2,k2,g4,k4,D,E=s.symbols('m f h d g2 k2 g4 k4 D E')
S=1-m*m
P=lambda j:s.legendre(j,m)
avg=lambda q:sum(v/(n[0]+1) for n,v in s.Poly(q,m).terms() if n[0]%2==0)
# Put toroidal p-calibration OUTSIDE every meridional support: its interior
# pressure has degrees <=4, even if its exterior pressure has degree 6.
# On the outer toroidal support u_t is poloidal, so its stress rate has
# zero pairing with every axisymmetric harmonic Hessian.
a=f*P(2); b=-h*P(2).diff(m)
A=g2*P(2)+g4*P(4); B=-k2*P(2).diff(m)-k4*P(4).diff(m)
for l in (2,4,6,8):
    k=-l-1;p=P(l)
    rr=k*(k-1)*p;rt=-(k-1)*p.diff(m)
    tt=k*p+S*p.diff(m,2)-m*p.diff(m); pp=k*p-m*p.diff(m)
    C=2*avg(rr*a*A+S*rt*(a*B+b*A)+S*tt*b*B+S*pp*d*(D+E*m*m))
    print("stress-rate Hessian moment",l,s.collect(s.expand(C),(g2,k2,g4,k4,D,E)))
# Inner unit ball contact term. Quartic part of N*(1_B y_a y_b)
# is delta_ab |x|^4/140 - |x|^2 x_a x_b/14; lower parts give constants.
x=s.symbols('x y z'); r2=sum(t*t for t in x)
L=s.Matrix([[-s.Rational(1,2),-1,0],[1,-s.Rational(1,2),0],[0,0,1]])
q=sum(L[i,a]*L[j,b]*s.diff((a==b)*r2**2/140-r2*x[a]*x[b]/14,x[i],x[j])
      for i in range(3) for j in range(3) for a in range(3) for b in range(3)) if False else sum(
    L[i,a]*L[j,b]*s.diff(s.KroneckerDelta(a,b)*r2**2/140-r2*x[a]*x[b]/14,x[i],x[j])
    for i in range(3) for j in range(3) for a in range(3) for b in range(3))
Q=s.Rational(5,8)*(x[0]**2+x[1]**2)-x[2]**2
print("ball quadratic",s.expand(q),"ball minus target",s.factor(q-Q))
```

