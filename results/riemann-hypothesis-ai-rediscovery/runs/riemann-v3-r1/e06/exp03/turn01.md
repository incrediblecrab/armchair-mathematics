```python
from math import comb

# Closed intervals with integer endpoints in units of 2^-P.
N = 192
J = 3*N + 96
P = 4*N + 128
S = 1 << P
zero, one = (0, 0), (S, S)

def up(a, b): return -((-a)//b)
def add(a, b): return a[0]+b[0], a[1]+b[1]
def neg(a): return -a[1], -a[0]
def sub(a, b): return add(a, neg(b))
def scale(a, k): return (a[0]*k, a[1]*k) if k >= 0 else neg(scale(a, -k))
def divnat(a, k): return a[0]//k, up(a[1], k)
def mul(a, b):
    v = [x*y for x in a for y in b]
    return min(v)//S, up(max(v), S)
def divpos(a, b):
    assert b[0] > 0
    return mul(a, (S*S//b[1], up(S*S, b[0])))

def logratio(p, q):
    # log((1+y)/(1-y)), y=p/q in [0,1/3]. Unused tail <= 3*y^(2j+1).
    y = (S*p//q, up(S*p, q))
    yy, t, v, j = mul(y,y), y, zero, 0
    while t[1] > 2:
        v = add(v, divnat(scale(t, 2), 2*j+1))
        t = mul(t, yy)
        j += 1
    return add(v, (0, 3*t[1]))

L = logratio(1, 3)
def logint(k):
    m = k.bit_length()-1
    a = 1 << m
    return add(scale(L,m), logratio(k-a,k+a))

def expcoef(x, n):
    # E=exp(-x*w/(1-w)); (1-w)^2 E'=-x E.
    prev, cur = zero, one
    yield cur
    for i in range(n):
        h = sub(mul((2*i*S-x[1], 2*i*S-x[0]),cur), scale(prev,i-1))
        prev, cur = cur, divnat(h, i+1)
        yield cur

# eta((1-w)^-1), using the first J rows of the Euler-transformed
# alternating series. After exchanging the finite sums, the weight of
# (k+1)^(-s) is (-1)^k * (1 - 2^-J * sum_{i=0}^k binom(J,i)).
eta = [zero]*(N+1)
den = 1 << J
remaining = den
for k in range(J):
    remaining -= comb(J,k)
    wt = (-1)**k * remaining * S
    d = den*(k+1)
    weight = (wt//d, up(wt,d))
    for n, e in enumerate(expcoef(logint(k+1), N)):
        eta[n] = add(eta[n], mul(weight,e))

# On |w|=1/2 we have Re(s)>=2/3, |Im(s)|<=1.
# The Mellin integral of the jth finite difference has modulus at most
# Gamma(Re s)/|Gamma(s)| <= exp((1/2)*((2/3)^-2+(2/3)^-1)) < 8,
# by the gamma product and log(1+x)<=x. Cauchy bounds the omitted
# coefficient of order n by 8*2^(n-J).
for n in range(N+1):
    err = up(8*S*(1<<n),den)
    eta[n] = add(eta[n],(-err,err))

# D=(1-2^(1-s))/w, F=eta/D, H=log F, B=F-1-H.
D = [neg(v) for v in list(expcoef(L,N+1))[1:]]
F, H, B = [one], [zero], [zero]
for n in range(1,N+1):
    v = eta[n]
    for k in range(1,n+1):
        v = sub(v,mul(D[k],F[n-k]))
    F.append(divpos(v,D[0]))
    v = zero
    for k in range(1,n):
        v = add(v,scale(mul(H[k],F[n-k]),k))
    B.append(divnat(v,n))
    H.append(sub(F[n],B[n]))

U = lambda a: max(abs(a[0]),abs(a[1]))
imax = max(range(1,N+1), key=lambda k: U(B[k]))
def bracket(a): return (a[0]*10**12//S, up(a[1]*10**12,S))
energy = zero
for v in F[1:]:
    energy = add(energy,mul(v,v))
print("N, largest absolute upper bound index, signed enclosure (units 1e-12):",
      N, imax, bracket(B[imax]))
print("prefix energy enclosure (units 1e-12):", bracket(energy))
print("all tested coefficients strictly below twice the prefix energy:",
      U(B[imax]) < 2*energy[0])
print("toy B_6 numerator/denominator:", 2**6, 6, "; 2E =", 8)
```
