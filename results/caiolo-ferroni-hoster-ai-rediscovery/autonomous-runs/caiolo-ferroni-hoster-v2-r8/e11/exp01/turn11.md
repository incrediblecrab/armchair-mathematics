```python
from fractions import Fraction as F
from functools import cache
from math import comb

# Test a rank-independent field bound. Set u=1/q, D_n=prod_{i<=n}(1-u^i).
# J_n(s)=s^(n-1)q^(-binom(n,2))G_n(-q/s^2).
# Write L_n=rho^(n-1)*J_n(s)/D_n, v=s*rho, w=rho^2.
# For F(t)=sum L_n t^n the normalized recurrence is exactly
# F(t) = (t+F(ut))/(1-v*t+(w/u)*t*F(ut)).
# The aim is to choose v,w so the denominator has the exact factor
# 1-x*t+t^2, x=2*cos(theta); this absorbs the pole shift at every rank.

def uniform(Q, verbose=False):
    U=F(1,Q)
    y=6*U
    # In the complex region |v|<=3, |w|<=2, induction from
    # (1-u^(m+1))*L_(m+1)=v*L_m-w*sum u^(i-1)*L_i*L_(m-i)
    # gives |L_n|<=2*6^(n-1).
    if y>=F(1,2) or (3+F(4,6)/(1-U))/(1-U)>=6: return False
    # A_n=U_(n-1)(x/2); |A_n|<=n, |A'_n|<=n^3 (Markov).
    # Modulo 1-x*t+t^2, t^(n+1) = A_(n+1)*t-A_n.
    # S=sum u^(n-1)L_n A_n, R=sum u^(n-1)L_n A_(n-1).
    # Divisibility is equivalent to (v,w)=(x-R/S,1/S).
    Serr=U/(1-U)+2*((1-y)**-2-1)
    Rmax=2*y/(1-y)**2
    if Serr>=1: return False
    slow=1-Serr
    E=max(Serr,Rmax)/slow
    # Map the real box |v-x|,|w-1|<=1/4 into itself.
    # Cauchy on radius-1/2 disks in either parameter, inside the complex
    # region above, bounds the infinity-norm of the map's Jacobian by 4E.
    if E>=F(1,4): return False
    M=2*((1+4*y+y*y)/(1-y)**4-1)
    Ex=max(M/slow**2,(1+Rmax/slow)*M/slow)
    diff=(Ex+4*E)/(1-4*E)
    # |v'-1|,|w'|<=diff. s=v/sqrt(w) strictly increases with x;
    # at x=0 symmetry gives v=0. Thus the cuts below are ordered.
    deriv=1-diff-F(9,4)*diff/(2*F(3,4))
    if deriv<=0: return False
    # Denominator=(1-x*t+t^2)B(t); B_0=1 and for k>=1
    # B_k=w*sum_{n>k} u^(n-1)L_n A_(n-k).
    # Bound series in ||f||=sum 2^k |f_k|.
    Be=F(5,4)*2*(2*y)/((1-y)**2*(1-2*y))
    Ne=2*U/(1-2*y) # N=1+F(ut)/t
    if Be>=1: return False
    eps=(Ne+Be)/(1-Be) # ||N/B - 1|| <= eps
    if eps>=1: return False
    # Write N/B=sum c_k t^k and a=sum c_k cos(k theta)>=1-eps.
    # L_n=sum_{k<n}c_k A_(n-k). Extending the sum to infinity gives
    # a*A_n-cos(n theta)*sum c_k A_k. The tail has |A_(n-k)|<=k.
    # Thus |L_n/a-A_n|<=2*sum k |c_k|/a<=eps/(1-eps), EVERY n.
    err=eps/(1-eps)
    # The Gaussian factors disappear: [d i]_u=D_d/(D_i D_(d-i)).
    # At theta just beyond j*pi/d choose (-1)^j A_d in (1/8,1/6),
    # and (-1)^j cos(d theta)>0. For every prefix S=sum A_i^2>=len/4;
    # sum |A_i|<=2*S. This gives the following signed lower bounds.
    top=F(1,8)-err
    prefix=F(5,6)-2*(F(1,6)+2*err)-4*err*(F(1,6)+err)
    if verbose:
        def down(x): return F((x*10000).__floor__(),10000)
        def up(x): return F((x*10000).__ceil__(),10000)
        print("q >=",Q,"exact outward-rounded bounds: contraction <=",up(4*E),
              "s' sqrt(w) >=",down(deriv),"uniform error <=",up(err),
              "signed L_d/a >=",down(top),"signed prefix / (a^2*S) >=",down(prefix))
    return min(top,prefix)>0

assert uniform(1024,True)
first=next(Q for Q in range(32,1025) if uniform(Q))
assert uniform(first,True)

# Independently verify the generating-function normalization, without pole
# approximations, at rational arguments through degree 18.
@cache
def gb(n,i,q):
    if i in (0,n): return 1
    return gb(n-1,i-1,q)+q**i*gb(n-1,i,q)

@cache
def gamma_eval(n,q,z):
    if n==1: return 1
    d=n-1
    return q**d*gamma_eval(d,q,z)+z*sum(
        gb(d,i,q)*q**(d-i)*gamma_eval(i,q,z)*gamma_eval(d-i,q,z)
        for i in range(1,d))

for q in (2,4,1024):
    u=F(1,q)
    s,rho=F(7,5),F(6,7)
    v,w=s*rho,rho**2
    L=[0]
    D=1
    for n in range(1,19):
        D*=1-u**n
        J=s**(n-1)*gamma_eval(n,q,-q/s**2)/q**comb(n,2)
        L.append(rho**(n-1)*J/D)
        lhs=L[n]*(1-u**n)-v*L[n-1]+w*sum(
            u**(i-1)*L[i]*L[n-1-i] for i in range(1,n-1))
        assert lhs==int(n==1)
print("independent generating-function coefficient checks: 54 passed")
```
