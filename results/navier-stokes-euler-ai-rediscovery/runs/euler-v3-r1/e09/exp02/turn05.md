```python
from fractions import Fraction as Q
from math import comb, factorial

# Inverse Fourier convention u(x) = integral exp(i*k.x) duhat(k).
# Radial mass-one bumps of radius eps; A=((0,1,1),(-1,0,0),(1,0,0)).
# Initial Fourier variation M <= 4, frequency bound K <= 4.
M, K = 4, 4
R = 8*K*M
eps = tmax = Q(1,2**100)

def certificate(p, c):
    # For Taylor order p, the p+1 leaves shift each atomic center by
    # at most eps, and the p normalized internal Euler multipliers have
    # norm <= 2K and change by <= 4eps. Include the root gradient change.
    width = M*(p+1)*(1+2*K*(p+1))*R**p*eps
    # Sum all orders j>p; bound at tmax after division by t**p.
    x = R*tmax
    tail = K*M*R**(p+1)*tmax*((p+2)-(p+1)*x)/(1-x)**2
    assert width + tail < c/64
    return (width+tail)/c

# For the full gradient use its increment from t=0. For the filtered
# gradient, orders below p=N+1 vanish even at finite width: the only
# reachable lower-order center uses N identical y-carriers, whose field
# is invariant under z-reflection; the filtered vertical gradient is odd.
print("entry, leading order, exact atom coefficient, certified relative error ceiling")
cases = [("full increment", 1, Q(2))]
b = [Q(1)]
for m in range(8):
    b.append(b[-1]*Q(4*m*m-3,4*(m+1)**2+1))
for N in (2,4,6,8):
    S = sum((-1)**m*comb(N,m)*b[m] for m in range(N+1))
    c = Q((2*N)**2,2**N*factorial(N+1))*S
    assert (N+2)*eps < Q(1,4)  # fixed filters equal 1 here, vanish outside radius 1/3
    cases.append((f"+/-(0,{2*N},0)", N+1, c))
for label,p,c in cases:
    rel = certificate(p,c)
    millionths = -((-10**6*rel.numerator)//rel.denominator)
    print(label,p,c,f"<= {millionths}/1000000")
```
