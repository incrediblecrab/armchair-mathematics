```python
from fractions import Fraction as F
from math import asin, cos, pi, sin

# Test a dimension-uniform large-field certificate. Put u=1/q and
# J_n(s,u)=s^(n-1) q^(-binom(n,2)) G_n(-q/s^2,q).
# J_1=1, J_2=s, and
# J_(m+1)=s*J_m - sum_i u^(i-1) [m i]_u J_i J_(m-i).
# At u=0, A_n=J_n(s,0)=U_(n-1)(s/2), so |A_n|<=n on [0,2].
#
# For u<=1/4, 1 <= [m i]_u <= (1-u)/(1-2*u) <= 1+2*u.
# Assuming |J_i|<=2*i, the error forcing in the Chebyshev recurrence
# is bounded by 4*u*m + 6*m*sum_{i>=2} i*u^(i-1) <= 36*u*m.
# Its Green function is A_(n-m), giving |J_n-A_n| <=
# 36*u*sum_{m<n} m*(n-m) <= 6*u*n^3. This closes the induction
# for n<=d if q>=384*d^3, giving uniform absolute error e=1/64.
e = F(1,64)
assert 4 + 6*F(2,1-F(1,4))**2/2 < 36
assert 6*F(1,384) == e

# Choose s=2*cos(theta) so lambda=(-1)^j*A_d is in [1/8,1/6]
# and (-1)^j*cos(d*theta)>0. Such an open interval exists just after
# theta=j*pi/d by continuity. There (-1)^(j+1)*A_(d-i) equals
# |cos(d*theta)|*A_i - lambda*cos(i*theta).
# S=sum_{i<=l} A_i^2 >= l/4 by pairing consecutive sine squares.
# Thus sum |A_i| <= 2*S. The signed, Gaussian-weighted perturbed prefix
# sum is >= margin*S, uniformly in prefix length and dimension:
margin = F(5,6) - F(3,2)*(2*(F(1,6)+2*e)+4*e*(F(1,6)+e))
assert margin>0 and F(1,8)>e
print("universal signed prefix lower bound / S:",margin,
      "; signed J_d lower bound:",F(1,8)-e,flush=True)

def cut(d,j):
    theta = pi*j/d
    target = 2*cos(theta+asin((7/48)*sin(theta))/d)
    sign = (-1)**j
    for b in range(1,54):
        D = 1<<b
        a = round(target*D)
        if not 0<a<2*D or abs(a/D-target)>1/(8*d*d): continue
        # C_n=D^(n-1)*A_n(a/D); all acceptance tests are exact.
        C = [0,1]
        for n in range(1,d+1):
            C.append(a*C[-1]-(C[-2]<<(2*b)))
        v = sign*C[d]
        T = 1<<(b*(d-1))
        if not 6*v<T<8*v: continue
        if sign*(C[d+1]-(C[d-1]<<(2*b)))<=0: continue
        return a,b,C
    raise ArithmeticError((d,j))

def test(d):
    prev=F(2)
    cuts=[]
    prefixes=0
    for j in range(1,d//2):
        a,b,C=cut(d,j)
        s=F(a,1<<b)
        assert s<prev
        prev=s
        cuts.append(1/s**2)
        # Independently sum rigorous product lower bounds at this rational s:
        # each J_i ranges independently over A_i+[-1/64,1/64],
        # and each Gaussian weight independently over [1,3/2].
        pref=0
        unit=1<<(b*(d-2))
        for i in range(1,d):
            h=d-i
            x=C[i]
            y=(-1)**(j+1)*C[h]
            low=4096*x*y-64*((abs(x)<<(b*(h-1)))+(abs(y)<<(b*(i-1))))-unit
            pref+=(2 if low>=0 else 3)*low
            assert pref>0,(d,j,i)
            prefixes+=1
    return cuts,prefixes

nc=np=0
for d in [*range(4,65),80,96,128,160,192,256]:
    cs,p=test(d)
    nc+=len(cs)
    np+=p
    if d in (6,8):
        print("d",d,"q >=",384*d**3,"rational cut magnitudes / q:",
              *map(str,cs),flush=True)
    if d in (32,64,96,160,256):
        print("through tested d",d,"cumulative exact cuts, prefix enclosures:",
              nc,np,flush=True)
```
