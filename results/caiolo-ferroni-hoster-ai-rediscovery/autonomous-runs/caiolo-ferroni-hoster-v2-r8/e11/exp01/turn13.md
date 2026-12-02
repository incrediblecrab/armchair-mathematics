```python
from fractions import Fraction as F
from functools import cache

# Strengthen the all-rank certificate by retaining the phase of the first
# two dominant poles instead of absorbing the entire phase into an error.
# H_n=sin(n theta)/sin(theta). With C=N/D as in the preceding run put
# a=sum c_k cos(k theta), b=sum c_k H_k/a, R=sqrt(1+b^2 sin^2(theta)).
# The normalized polynomial differs from R*sin(n theta-phi)/sin(theta)
# by at most eta=sum_{k>=2}(k-1)|c_k|/a, where phi=atan(b*sin(theta)).
# Select d theta=j*pi+phi+asin(lambda*sin(theta)). The signed reflected
# factor, divided by R, differs from cos(alpha)*H_i-lambda*cos(i theta)
# by at most eta. For a prefix S=sum H_i^2, l<=4S. In addition
# sum H_i cos(i theta)=H_l H_(l+1)/2 >= -1/4 >= -S/4 on [0,pi/2].

def certificate(Q, radius, report=False):
    u=F(1,Q)
    r=F(1,32)
    # Use a smaller complex parameter neighborhood when q is moderate.
    # Fixed-point box radius is h; Cauchy-circle radius is radius-h.
    # Complex box |Y-x|,|W-1| <= radius, 0<=x<=2.
    V=2+radius
    W=1+radius+u*V**2
    def step(m,b,c):
        return (V*u**(m-1)*b+W*u**(2*m-4)*c/(1-u**(m-1)))/(1-u**m)
    T=step(3,1+radius,2+radius)
    if step(4,T,1+radius)>T*r or step(5,r,1)>r*r: return
    Ey=T/(1-r)**2
    E=T*(2-r)/(1-r)**2
    if E>=radius: return
    # Brouwer plus strict Cauchy contraction on the invariant real box.
    J=2*E/(radius-E)
    if J>=1: return
    Ex=T/(1-r)**4
    delta=(Ex+J)/(1-J)
    wmin=(1-u)*(1-u*u)*(1-E)-u*(2+Ey)**2
    deriv=2*(1-E)*(1-delta)-(2+Ey)*delta
    if min(wmin,deriv)<=0: return
    # Redo b-tail majorization on the much smaller REAL fixed-point box.
    V=2+Ey
    W=max(1+E,u*V*V)  # w>0, in particular w <= (1-u)(1-u²)W_parameter
    T=step(3,1+E,2+Ey)
    if step(4,T,1+E)>T*r or step(5,r,1)>r*r: return
    yy=r*u
    dt=T/(1-r)**3
    dp=T/(1-r)**4
    if dt>=1: return
    # Exact first coefficient c1=Y/(1+u_actual)-x. The fixed point
    # has Y>=0 (Y'>0 and Y(0)=0), so c1 <= Ey, including at u=0.
    cpos=T/(1-r)**2
    cabs=(2+Ey)*u+cpos
    # Componentwise majorant of (1-Dtail)^(-1) times a numerator:
    # start with c1 directly, then for n>=2 use N_n-D_n-(Dtail*Ctail)_n.
    n2=(1+E)*u**2+T*u**3/(1-yy)
    n2p=2*(1+E)*u**2+T*u**3*(3-2*yy)/(1-yy)**2
    d1=T/(1-r)**2
    h0=cabs+n2+(dt-d1)
    h1=cabs+n2p+(dp-d1)
    m0=h0/(1-dt)
    m1=(h1+dp*m0)/(1-dt)
    if m0>=1: return
    a=1-m0
    eta=(m1-m0)/a
    B=m1/a
    bp=(cpos+m1-cabs)/a
    lam=F((eta*100000).__floor__()+1,100000)
    if lam**2*(1+B**2)>=1: return
    margin=1-lam**2-max(2*(bp+lam),B/4)-4*B*lam-4*eta*(1+lam+B+eta)
    if margin<=0: return
    if report:
        up=lambda x:F((x*100000).__ceil__(),100000)
        down=lambda x:F((x*100000).__floor__(),100000)
        print("all q >=",Q,"complex radius",radius,
              "contraction <=",up(J),"2WY'-YW' >=",down(deriv),
              "|b| <=",up(B),"positive b <=",up(bp),
              "tail eta <=",up(eta),"lambda",lam,"prefix margin >=",down(margin))
    return margin

for Q in range(2,26):
    good=[(m,r) for i in range(2,49)
          for r in [F(i,16)] for m in [certificate(Q,r)] if m is not None]
    if good:
        r=max(good)[1]
        certificate(Q,r,True)
        break

# Check the improved signed-prefix identity independently at rational
# x=2*cos(theta) and every length <=256, using only integer recurrences.
from math import gcd
checks=0
for den in (8,13,31,64):
    for num in range(1,2*den):
        if gcd(num,den)>1: continue
        H=[0,1]
        for i in range(1,257):
            H.append(num*H[-1]-den**2*H[-2])
        # H_i here has positive scale den^(i-1).
        S=0
        U2=0
        for i in range(1,257):
            S=den**2*S+H[i]**2
            U2=den**2*U2+H[i]*(H[i+1]-den**2*H[i-1])
            assert U2==H[i]*H[i+1]
            assert 2*U2>=-den**(2*i-1)
            assert 4*S>=i*den**(2*i-2)
            checks+=1
print("exact Chebyshev prefix checks",checks)
```
