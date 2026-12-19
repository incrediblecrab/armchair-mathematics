```python
from math import factorial, prod

# Uniform certificate for m >= 9, without extrapolating the observed floors.
# Put h=m^4, n=mh, S=m(m-1)/2, D_m=prod(i! for 0<=i<m).
# The bounds (t/e)^t <= t! <= 3 sqrt(t)(t/e)^t give
# n!/(h!)^m >= m^n/(3 sqrt(h))^m.
# The remaining hook factors satisfy
# prod_{i<m,1<=j<=i}(h+j) <= h^S exp(S*m/h) < 2 h^S.
# Hence f >= m^n/h^(m^2/2) whenever D_m >= 2*3^m.
D6 = prod(factorial(i) for i in range(6))
assert D6 >= 2*3**6  # persists since D_{m+1}/D_m = m!
print("Hook prefactor base at m=6:", D6, ">=", 2*3**6)

# (1-1/m^2)^(-m^2) > 1+1+1/2+1/6 = 8/3 by the binomial series.
# Thus B_m >= c_m^(2*m^2), c_m=(8/3)^m/m^4.
# For m>=9, c_{m+1}/c_m >= (8/3)*(9/10)^4.
p, q = 8**9, 3**9 * 9**4
assert 8*9**4 > 3*10**4 and p > q
assert p**162 > 3*q**162
print("Lower bound on c_{m+1}/c_m:", 8*9**4, "/", 3*10**4)
print("c_9:", p, "/", q)
print("Uniform integer lower bound on B_m for m>=9:", p**162 // q**162)
```
