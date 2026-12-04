```python
from fractions import Fraction as F
from math import factorial
from sympy import bernoulli

T, D = 2**180, 10**24

def floor(x):
    return x.numerator // x.denominator

def ceil(x):
    return -floor(-x)

def atan_inv(q, N=48):
    a = sum(F((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(N))
    b = a + F((-1)**N, (2*N+1)*q**(2*N+1))
    return min(a,b), max(a,b)

a,b = atan_inv(5)
c,d = atan_inv(239)
pl = F(floor(T*(16*a-4*d)), T)
pu = F(ceil(T*(16*b-4*c)), T)

def log_reduced(x):
    assert 1 <= x <= 2
    t = (x-1)/(x+1)
    N = 60
    terms = [2*t**(2*k+1)/(2*k+1) for k in range(N)]
    tail = 2*t**(2*N+1)/((2*N+1)*(1-t*t))
    return (F(sum(floor(T*z) for z in terms), T),
            F(sum(ceil(T*z) for z in terms) + ceil(T*tail), T))

l2,u2 = log_reduced(F(2))

def log_bounds(x):
    assert x >= 1
    k = 0
    while x >= 2:
        x /= 2
        k += 1
    l,u = log_reduced(x)
    return k*l2+l, k*u2+u

H = []
for j in range(1,9):
    s = 2*j
    p,q = bernoulli(s).as_numer_denom()
    # B(s) = b*pi**s, by Euler's even-zeta formula.
    b = F(abs(int(p))*(s-1)*2**s, int(q)*8*s*s*factorial(s))
    if j <= 2:
        assert b == [F(1,96), F(1,1920)][j-1]
    xl = F(floor(T/(b*pu**s)), T)
    xu = F(ceil(T/(b*pl**s)), T)
    hl,hu = log_bounds(xl)[0], log_bounds(xu)[1]
    h = floor(D*hl)
    assert h <= D*hl <= D*hu < h+1
    H.append(h)

# K0 uses h_j rounded down. Every entry error is <1/D,
# hence |vᵀ(K-K0)v| <= (8/D)*vᵀv.
K0 = [[F(H[i]+H[j], D*(2*i+2*j+3)) for j in range(8)] for i in range(8)]
err = F(8,D)

def pivots(shift):
    A = [[K0[i][j] - (shift if i==j else 0) for j in range(8)] for i in range(8)]
    piv = []
    for k in range(8):
        p = A[k][k]
        piv.append(p)
        if p <= 0:
            break
        for i in range(k+1,8):
            for j in range(k+1,8):
                A[i][j] -= A[i][k]*A[k][j]/p
    return piv

for n in range(1,80):
    lo,hi = F(1,2**n), F(2,2**n)
    L,U = pivots(lo+err), pivots(hi-err)
    if min(L)>0 and U[-1]<0:
        print("floor(10^24 h_j), j=1..8:", H)
        print(f"2^-{n} < lambda_min(K) < 2^-{n-1}")
        print("shifted LDL pivot signs:",
              ''.join('+' if x>0 else '-' for x in L),
              ''.join('+' if x>0 else '-' for x in U))
        break
else:
    raise ArithmeticError("dyadic bracket not certified")
```
