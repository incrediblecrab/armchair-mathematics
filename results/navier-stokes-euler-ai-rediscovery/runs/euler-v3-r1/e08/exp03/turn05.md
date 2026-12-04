```python
import sympy as s
m, u, r, g = s.symbols('m u r g', real=True)
# K = 4*pi*r^5 Hess(h), h=(3m^2-1)/(4*pi*r^3).
# Frame n, (ez-m*n)/sqrt(1-m^2), and azimuth; u=m^2.
rr, tt, pp = 36*u-12, 9-21*u, 3-15*u
rt2 = 24**2*u*(1-u)
assert s.expand(rr+tt+pp)==0
for L in [-12,24]:
    print("det(K_meridional - L Id), L =",L,":",s.factor((rr-L)*(tt-L)-rt2))
# Diagonals are in [-12,24]; so K >= -12 Id and K <= 24 Id,
# both sharp. Negative exterior stress costs at least pi*r^5/3 per unit.
a=(3*m**2-1)/2
t2=9*m**2*(1-m**2)/4
p2=g**2*(1-m**2)
# For an affine strain + swirl, the signed *physical* annulus stress
# is zero (not the same thing as its nonzero cutoff-transition stress).
ff=rr.subs(u,m*m)*a*a-72*a*m**2*(1-m**2)+tt.subs(u,m*m)*t2+pp.subs(u,m*m)*p2
assert s.integrate(ff,(m,-1,1))==0

I0=s.integrate(r**-3,(r,1,2))
I2=s.integrate(r**-5,(r,1,2))
print("doubling multipliers I0,I2,ratio:",I0,I2,I2/I0)
# Normalize signed physical dyadic shell works by a known positive total
# negative exterior work Q.  Their positive parts p_j satisfy sum p_j>=1
# and sum 32^j*p_j<=M=3*integral w*E_exterior/(pi*d^5*Q).
# Sharp inverse budget: C_n=(32^n-1)/(31*n), C_n<=M<=C_(n+1).
C=lambda n:s.Rational(32**n-1,31*n)
lower=lambda M,n:(32**n-M)/(n*32**n-s.Rational(32**n-1,31))
for n in range(1,9):
    assert lower(C(n),n)==s.Rational(1,n)
    assert lower(C(n+1),n)==s.Rational(1,n+1)
    M=(C(n)+C(n+1))/2
    b=lower(M,n)
    # Maximally spread abstract signal: saturate the first n shells,
    # then put the remainder on shell n. This checks exact LP sharpness.
    assert 0<=1-n*b<=b
    assert s.expand(sum(32**j*b for j in range(n))+32**n*(1-n*b)-M)==0
print("minimum peak signed fraction for normalized budgets 2,10,100,1000:")
for M in [2,10,100,1000]:
    n=next(n for n in range(1,10) if C(n)<=M<=C(n+1))
    print(M,lower(M,n))
```
