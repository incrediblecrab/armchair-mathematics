```python
import sympy as s
m = s.symbols('m')
f,h,k,F,H = s.symbols('f h k F H')
P2, P4 = (s.legendre(n,m) for n in (2,4))
U,B = f*P2,(3*f+h)*P2.diff(m)/6
V,C = F*P4,(3*F+H)*P4.diff(m)/20
# Spherical components divided by radius are (U,-sin(theta)*B,0).
cross = (72*m*m-24)*U*V -48*m*(1-m*m)*(U*C+V*B) + 2*(9-21*m*m)*(1-m*m)*B*C
ang = s.expand(s.integrate(cross,(m,-1,1))/2)
print("l=2 x l=4 pressure-Hessian time derivative shell:",ang)
print("after log-radius integration by parts, weight of F:",
      ang.diff(F)-h*ang.diff(H,f)-k*ang.diff(H,h))
# Derive source for (D-2)(D+7)F, F = d_t f_4, via transported q=omega_phi/cyl_radius.
dq,Q = s.symbols("dq Q") # q=m Q, dq=DQ
qt=-f*P2*m*dq-(1-m*m)*B*Q
c4=s.expand(qt).coeff(m,3)/s.expand(P4.diff(m)).coeff(m,3)
print("P4' coefficient of q_t:",s.factor(c4))
j=s.symbols('j')
print("source for (D-2)(D+7)F:",
      s.expand(-20*c4.subs({Q:-(5*h+k)/2,dq:-(5*k+j-5*h-k)/2})))
```
