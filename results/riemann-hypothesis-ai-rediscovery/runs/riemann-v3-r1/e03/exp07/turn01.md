```python
from fractions import Fraction as F
from math import factorial

# Outward-rounded fixed-point log on [1,2] via 2 atanh((x-1)/(x+1)).
B = 1 << 80
def ceildiv(a,b): return -((-a)//b)
def logred(a,b):
    assert b <= a <= 2*b
    lo = B*(a-b)//(a+b)
    hi = ceildiv(B*(a-b),a+b)
    sl, sh = lo*lo//B, ceildiv(hi*hi,B)
    L = U = 0
    for j in range(32):
        L += (2*lo)//(2*j+1)
        U += ceildiv(2*hi,2*j+1)
        lo, hi = lo*sl//B, ceildiv(hi*sh,B)
    # Omitted log tail <= 2*(1/3)^65/(65*(1-1/9)) < 1/B.
    assert 18*B < 8*65*3**65
    return L,U+1
l2,u2 = logred(2,1)
def logint(n):
    k = n.bit_length()-1
    l,u = logred(n,1<<k)
    return k*l2+l,k*u2+u

N = 1 << 15
L,U = [0]*3,[0]*3
HL = HU = 0
for n in range(1,N+1):
    l,u = logint(n)
    d = n*n
    for j,(a,b,c) in enumerate([(B,B,d),(l,u,d),(l*l,u*u,d*B)]):
        L[j] += a//c
        U[j] += ceildiv(b,c)
    HL += B//n
    HU += ceildiv(B,n)

# Integral bounds for the decreasing tails of log(x)^j/x².
def integral(j,n,side):
    x = F(logint(n)[side],B)
    return sum(F(factorial(j),factorial(i))*x**i for i in range(j+1))/n
S = [(F(L[j],B)+integral(j,N+1,0), F(U[j],B)+integral(j,N,1))
     for j in range(3)]
(z,Z),(a,A),(b,C) = S

# gamma: |H_N - log N - gamma - 1/(2N)| <= 1/(2N²).
# In the kth unit integral of (u-1/2)/(k+u)^2 subtract the constant
# 1/k² from the weight; bounding by half its oscillation telescopes.
g = F(HL-logint(N)[1],B)-F(1,2*N)-F(1,2*N*N)
G = F(HU-logint(N)[0],B)-F(1,2*N)+F(1,2*N*N)

# pi² = 6*zeta(2); log pi = log(6*zeta(2))/2.
def log6z(x,side):
    y = 6*x/8
    return F(3*(l2,u2)[side]+logred(y.numerator,y.denominator)[side],B)
D = (F(3,2)-log6z(Z,1)/4-G/2-A/z,
     F(3,2)-log6z(z,0)/4-g/2-a/Z)
Dp = (-F(5,4)+z/4+b/Z-(A/z)**2,
      -F(5,4)+Z/4+C/z-(a/Z)**2)
assert Dp[0] > 0
scale = 10**8
for name,(l,u) in [
    ('2D(2)',(2*D[0],2*D[1])),
    ('3Dprime(2)',(3*Dp[0],3*Dp[1])),
    ('margin',(2*D[0]-3*Dp[1],2*D[1]-3*Dp[0]))]:
    print(name, '[', (l*scale).__floor__(), ',', (u*scale).__ceil__(), '] /',scale)
```

