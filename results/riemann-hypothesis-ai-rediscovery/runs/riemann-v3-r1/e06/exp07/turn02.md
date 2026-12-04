```python
from fractions import Fraction as F
from math import factorial, isqrt

# Bound the signed coefficients by certifying the reciprocal on |w| <= 99/100.
# The part with Re(S(w)) <= 17/16 is inside [1/2,17/16] + i[-13,13].
# Use F16(s)=(s-1)*sum_{n<16} n^-s + (16+(s-1)/2+s*(s-1)/192)*16^-s.
D, K = 1 << 42, 128
B = 192*K*K

def logpart(y):
    u = (y-1)/(y+1)
    return 2*sum(u**(2*j+1)/(2*j+1) for j in range(25))

def floorD(x):
    return (D*x.numerator)//x.denominator

def phases(n):
    j = n.bit_length()-1
    x = (j*logpart(F(2)) + logpart(F(n, 2**j)))/K
    # The log tail is < 2*(j+1)*(1/3)^51/(1-1/9).
    # At x < 1/32, either Taylor remainder here is < 1/D.
    C = floorD(sum((-1)**k*x**(2*k)/factorial(2*k) for k in range(5)))
    S = floorD(-sum((-1)**k*x**(2*k+1)/factorial(2*k+1) for k in range(5)))
    X,Y = D,0
    out = []
    for b in range(13*K+1):
        out.append((X,Y))
        X,Y = (X*C-Y*S)//D, (X*S+Y*C)//D
    return out

def amplitude(n,a):
    h = D**K // n**a
    for _ in range(7):
        h = isqrt(h)
    return h

T = [None] + [phases(n) for n in range(1,17)]
best_num, best_den, best_at = 1, 0, None
for a in range(K//2, 17*K//16+1):
    A = [None] + [amplitude(n,a) for n in range(1,17)]
    for b, row in enumerate(zip(*T[1:])):
        X = sum(A[n]*row[n-1][0]//D for n in range(1,16))
        Y = sum(A[n]*row[n-1][1]//D for n in range(1,16))
        U,V = (A[16]*v//D for v in row[15])
        d = a-K
        L = 16*B + 96*K*d + d*a - b*b
        M = 96*K*b + (a+d)*b
        re = 192*K*(d*X-b*Y) + L*U-M*V
        im = 192*K*(d*Y+b*X) + L*V+M*U
        num = (re*re+im*im)*K*K
        den = (B*D*(K+b))**2
        if best_den == 0 or num*best_den < best_num*den:
            best_num,best_den,best_at = num,den,(a,b)

print("grid points", (17*K//16-K//2+1)*(13*K+1))
print("minimum approximated |F16|/(1+t), floor in millionths:",
      isqrt(10**12*best_num//best_den), "at", best_at, "over", K)
# On the whole box |F16'| <= 21+22|s-1|; EM error <= 49|s-1|/288.
# A nearest grid point is at distance < 1/160 and |s-1| <= t_grid+51/100.
# The fixed-point approximation has absolute error < 1/100000.
for p in (0,1):
    # Constant term and slope of the total error as an affine function of t_grid.
    err = ((F(21)+22*F(51,100))/160 + F(49,288)*F(51,100) + F(1,100000)
           if p == 0 else F(22,160)+F(49,288))
    print("error coefficient", p, err, "ceil in millionths",
          -((-err*10**6).__floor__()))
```
