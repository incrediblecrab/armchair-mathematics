```python
from fractions import Fraction as F
from collections import defaultdict
import sympy as s

# rho is spherical radius. On rho<=1 use the prescribed affine velocity.
# On 1<rho<2 use u_r=f P2, u_theta=h d_theta P2, u_phi=f sin(theta).
# This splice matches f=rho to order 3 at 1 and zero to order 3 at 2.
r,y=s.symbols('r y')
T=s.series((1+y)**14/(1-y)**4,y,0,4).removeO()
N=s.Poly((2-r)**4*T.subs(y,r-1),r)
f={n-13:F(int(c)) for (n,),c in N.terms()}
h={n:(n+2)*c/6 for n,c in f.items()}
def I(n):
    assert n != -1
    return (F(2)**(n+1)-1)/(n+1)

# Interior initial pressure minus Q, including the affine-ball contact term.
C={2:F(107,140),4:F(0)}
for n,fn in f.items():
    for m,fm in f.items():
        C[2]+=F(24,35)*fn*(fm-2*h[m])*I(n+m-3)
        C[4]+=F(12,7)*(fn-2*h[n])*(fm-2*h[m])*I(n+m-5)

# Compute the FULL u_t on the collar conditional on p=Q+const in the ball.
# Once the exterior shells calibrate p, these Cauchy data for each radial
# pressure ODE are exact regardless of the exterior velocities.
g={j:defaultdict(F) for j in (2,4)}
k={j:defaultdict(F) for j in (2,4)}
pp={j:defaultdict(F) for j in (2,4)}
E=defaultdict(F)  # mu^2 coefficient of u_t,phi / sin(theta)
for n,fn in f.items():
    for m,fm in f.items():
        hn,hm=h[n],h[m]
        q=n+m-1
        a2=F(2,21)*((7+3*m)*fn*fm+9*fn*hm-9*hn*hm)
        b2=F(1,21)*(7*fn*fm+3*(1+m)*fn*hm+9*hn*hm)
        a4=F(18,35)*(m*fn*fm-4*fn*hm+4*hn*hm)
        b4=F(9,35)*((1+m)*fn*hm-4*hn*hm)
        E[q]+=-F(3,2)*(m+1)*fn*fm+6*hn*fm
        for j,a,b in ((2,a2,b2),(4,a4,b4)):
            p=-((q+2)*a-j*(j+1)*b)/((q+1)*(q+2)-j*(j+1))
            pp[j][q+1]+=p
            g[j][q]+=-a-(q+1)*p
            k[j][q]+=-b-p
for j in (2,4):
    V=F(-13,12) if j==2 else F(0)
    W=2*V
    V-=sum(pp[j].values())
    W-=sum(d*p for d,p in pp[j].items())
    for d,p in ((j,(W+(j+1)*V)/(2*j+1)),(-j-1,(j*V-W)/(2*j+1))):
        g[j][d-1]-=d*p
        k[j][d-1]-=p
    # The degree-zero radial mode of u_t vanishes by incompressibility
    # and regularity at the origin.

# In the ball u_t=u, so the p_t contact residual is twice the p residual.
Ct={2:F(107,70),4:F(0),6:F(0)}
modes=set(g[2])|set(g[4])
for n,fn in f.items():
    hn=h[n]
    for q in modes:
        A,B,H,K=g[2][q],k[2][q],g[4][q],k[4][q]
        vals={
            2: ((48*fn-48*hn)*A-48*fn*B+(48*fn+64*hn)*H-16*fn*E[q])/35
               +(-F(32,7)*fn-8*hn)*K,
            4: F(24,7)*(fn-2*hn)*(A-2*B)
               +((400*fn-240*hn)*H+(-1360*fn+480*hn)*K)/231,
            6: F(560,143)*(fn-2*hn)*(H-4*K)}
        for j,v in vals.items():
            Ct[j]+=v*I(n+q-j-1)
print("T =",T)
for label,vals in (("p-Q core",C),("p_t-2Q calibrated core",Ct)):
    for j,v in vals.items():
        print(label,j,v,"enclosure in thousandths:",v*1000//1,v*1000//1+1)
```
