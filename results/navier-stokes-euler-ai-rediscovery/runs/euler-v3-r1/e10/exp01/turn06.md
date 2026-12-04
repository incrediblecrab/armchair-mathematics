```python
from fractions import Fraction as F
import sympy as s

# Exact full-pressure self response of a meridional actuator on 1 < r < 2.
# D = r d/dr. Apply (D+1)(D-8)(D-12) BEFORE taking the velocity,
# so the three remote-pressure moments vanish also after smooth approximation.
r = s.symbols('r')
seed = s.Poly(r**13*(r-1)**6*(2-r)**6, r)
f = {n: F(int(c)*(n+1)*(n-8)*(n-12)) for (n,),c in seed.terms()}
h = {n: (n+2)*c/6 for n,c in f.items()}
def moment(n):
    assert n != -1
    return (F(2)**(n+1)-1)/(n+1)
print("remote moments", [sum(c*moment(n+a) for n,c in f.items()) for a in (-13,-9,0)])

# A = (u.grad)u = sum_j (a_j P_j, b_j d_theta P_j, 0).
# For a source pair at power r^q the pressure particular solution is
# p_j = -[(q+2)a_j-j(j+1)b_j] r^(q+1) / [(q+1)(q+2)-j(j+1)].
# This includes the self-pressure inside the actuator; all homogeneous
# corrections at degrees 2,4 pair to zero by the three exact moments.
g, k = {2:{},4:{}}, {2:{},4:{}}
for n,fn in f.items():
    for m,fm in f.items():
        hn,hm = h[n],h[m]
        q=n+m-1
        a2=F(2,21)*(3*m*fn*fm+9*fn*hm-9*hn*hm)
        b2=F(1,21)*(3*(1+m)*fn*hm+9*hn*hm)
        a4=F(18,35)*(m*fn*fm-4*fn*hm+4*hn*hm)
        b4=F(9,35)*((1+m)*fn*hm-4*hn*hm)
        for j,a,b in ((2,a2,b2),(4,a4,b4)):
            p=-((q+2)*a-j*(j+1)*b)/((q+1)*(q+2)-j*(j+1))
            g[j][q]=g[j].get(q,0)-a-(q+1)*p
            k[j][q]=k[j].get(q,0)-b-p

resp={2:F(0),4:F(0),6:F(0)}
for n,fn in f.items():
    hn=h[n]
    for q in g[2]:
        A,B,C,D=g[2][q],k[2][q],g[4][q],k[4][q]
        vals={
            2: ((48*fn-48*hn)*A-48*fn*B+(48*fn+64*hn)*C)/35
               +(-F(32,7)*fn-8*hn)*D,
            4: F(24,7)*(fn-2*hn)*(A-2*B)
               +((400*fn-240*hn)*C+(-1360*fn+480*hn)*D)/231,
            6: F(560,143)*(fn-2*hn)*(C-4*D)}
        for l,v in vals.items():
            resp[l] += v*moment(n+q-l-1)
for l,v in resp.items():
    print("l =",l,"exact self coefficient =",v,"rational unit enclosure:", v//1, v//1+1)
print("dilation determinant at 3,9,27:",
      s.factor(s.Matrix([[s.Rational(R)**(-l-1) for R in (3,9,27)] for l in resp]).det()))
```
