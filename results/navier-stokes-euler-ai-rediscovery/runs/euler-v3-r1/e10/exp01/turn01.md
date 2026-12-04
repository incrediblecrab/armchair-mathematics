```python
import sympy as s
mu, f, h, d, e = s.symbols("mu f h d e", real=True)
S = 1-mu**2
P = lambda l: s.legendre(l,mu)
avg = lambda expr: sum(c / (n[0]+1) for n,c in s.Poly(expr,mu).terms() if n[0]%2 == 0)
# <u_i u_j Hess_ij(r^k P_l)> / r^(k-2), with
# u_r=f P_2, u_theta=-sin(theta) h P'_2, u_phi=sin(theta)(d+e mu^2).
# The regular and irregular solid harmonics test exterior and interior
# pressure moments, respectively. All coefficients include 1/(4 pi).
def pair(l,k):
    p=P(l)
    rr=k*(k-1)*p
    rt=-(k-1)*p.diff(mu)  # sin(theta) factored out
    tt=k*p+S*p.diff(mu,2)-mu*p.diff(mu)
    pp=k*p-mu*p.diff(mu)
    pol=avg(rr*(f*P(2))**2-2*S*rt*f*h*P(2)*P(2).diff(mu)
            +tt*S*(h*P(2).diff(mu))**2)
    tor=avg(pp*S*(d+e*mu**2)**2)
    return s.factor(pol),s.factor(tor)
for l in range(0,9,2):
    print("l =",l,"interior",pair(l,-l-1),"exterior",pair(l,l))
```
