```python
from fractions import Fraction as F
from math import comb, log2

# Major/minor axes R,1. On the ellipse w=R cos(theta)+i sin(theta)
# equals a*t+b/t. M(i,j) is the constant term of w^i conjugate(w)^j.
def moment(i,j,a,b):
    if (i+j)%2:
        return F(0)
    h=(i+j)//2
    return sum(comb(i,l)*comb(j,h-l)*a**(j-h+2*l)*b**(i+h-2*l)
               for l in range(max(0,h-j),min(i,h)+1))

for R in [F(3,2),F(2),F(7,3)]:
    a,b=(R+1)/2,(R-1)/2
    d=a*b
    for n in range(2,10):
        m=2*n-1
        e=moment(m+1,0,a,b)
        f=moment(m,1,a,b)
        assert e==comb(2*n,n)*d**n
        # For x=alpha Re w+beta Im w the weighted odd moment is
        # <x w^m> = binom(m,n)*d^(n-1)*(R^2 alpha+i beta)/2.
        assert (e+f)/2==comb(m,n)*d**(n-1)*R**2/2
        assert (f-e)/2==comb(m,n)*d**(n-1)/2
    print("R =",R,": full rank for every tilt in tested orders")

# Perturb the y-even branch of the aligned R=2 ellipse by the FREE
# harmonic B Im(w^m) at even m; all other free imaginary coefficients zero.
# Reflection identifies B with -B for the two area constraints.
# The FIRST quadratic-in-B period contribution occurs at n=m-1.
# The weighted difference there has a factor of radius, so it has no
# quadratic contribution yet. The forced change in Re(w^(2m-2)) is
# B^2 * m/2 * <Im(w^m)^2>/<Re(w^(2m-2))>. No PDE lower jet enters.
a,b=F(3,2),F(1,2)
for m in [4,8,16,32,64,128,256]:
    norm=moment(m,m,a,b)
    imsq=(norm-moment(2*m,0,a,b))/2
    diag=moment(2*m-2,0,a,b)
    gain=F(m,2)*imsq/diag
    assert gain>0
    if m<=8:
        print("degree",m,"exact quadratic gain",gain)
    print("degree",m,"(gain/m)^(1/m) =",
          round(2**((log2(gain.numerator)-log2(gain.denominator)-log2(m))/m),8))
print("Exponential base for general R>1 is R^2/(R^2-1), hence 4/3 at R=2.")
```
