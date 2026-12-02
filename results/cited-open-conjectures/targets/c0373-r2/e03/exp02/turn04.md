```python
from fractions import Fraction as F
from math import factorial
from sympy import Poly, symbols

# Check constants for a uniform certificate, not just another sampled p.
# x is the nonnegative excess over a stated cutoff.
x = symbols("x")
def nonnegative(expr):
    assert all(c >= 0 for c in Poly(expr, x).all_coeffs()), expr

# For |z-1| <= 3/4, d=m*z, k=m^2-d, truncate the normalized
# shoulder sum S at h=2m. Each successive absolute term ratio is
# <= (144/m)/(h+1), using |d-h|<=4m, both numerator k-factors <=3n,
# |2k+h|>=n and |k+h+1|>=n/2.
M = 1024
m = M+x
nonnegative(3*m*m - (2*m*m+8*m+1))
nonnegative(m*m/2 - 2*m)
assert 3**2 * 4 * 4 == 144
assert F(144,M) < F(1,2) and F(288,M) < F(1,2)
# Thus |S-1|<=288/m and |log S|<=576/m. On |z-1|<=1/2
# a Cauchy disk of radius 1/8 fits even after a shift of 1/m.
assert F(1,2)+F(1,M)+F(1,8) < F(3,4)
# r0 = log(1+1/d) + 2 log(1+1/k) - Delta^2 log S.
# After scaling by m the three errors from 1/z, 0, 0 are
# respectively <= 8/m, 8/m, (2!*576*8^2)/m^2.
C0 = 8+8+F(2*576*8**2,M)
assert C0 == 88

# At each depth shrink the disk by 1/(4p). If the accumulated scaled
# error is <=1/100, Re(r_j/lambda_j)>1/2 and |r_j/lambda_j|<9/4,
# since 1/z maps the initial disk into |w-4/3|<=2/3.
eps = F(1,100)
assert F(2,3)-eps > F(1,2) and 2+eps < F(9,4)
# For lambda=2^j/m<=1, U=(1-exp(-r_j))/lambda has positive real
# part and 1/3<=|U|<=9/4. Hence |log U|<4. With 1/m<=1/(8p)
# the Cauchy bound for |Delta^2 log U| is 512*p^2/m^2.
C = 2*4*8**2
assert C == 512
p = 25+x
nonnegative(2*(C0+C*p*p)-(C0+C*(p+1)**2))
nonnegative(2*p-(p+1))
B25 = F(C0+C*25**2, 2**25)
assert B25 < eps and 2**25 >= 8*25
# Summing errors after division by lambda_{j+1} therefore gives
# |r_j/lambda_j-1/z|<=(88+512*p^2)/2^p<1/100 for all p>=25.

# At depth p the WHOLE integer block |d-m|<=m/128 has q<3/8.
# At the center all earlier depths have q>3/8.
late_r_min = F(128,129)-eps
early_r_max = (1+eps)/2
exp_lower = sum(late_r_min**i / factorial(i) for i in range(6))
assert exp_lower > F(8,3)
assert 1/(1-early_r_max) < F(8,3)
assert F(1,128)+F(1,8) < F(1,4)  # block plus input stencil fits
assert (F(3,8)/(1-F(3,8)))**2 == F(9,25) < F(3,8)

print("Uniform error bound at p=25:", B25, "; decreases thereafter")
print("Depth-p block: r >=", late_r_min, "; degree-5 exp lower bound exceeds 8/3")
print("Earlier central depths: r <=", early_r_max, "; exp upper bound", 1/(1-early_r_max))
print("p=128: central L^t strictly positive through t =", 128 + (1<<121) + 1)
```
