```python
from math import factorial
from sympy import I, Rational, bernoulli, expand
from mpmath import iv

# Exact toy cluster.
nodes = (1, I/10, -I/10)
T = [expand(sum(z**k for z in nodes)) for k in range(5)]
assert T[0]*T[2] - T[1]**2 == Rational(97, 50)
assert T[4] - 2*T[3] + T[2] == -Rational(99, 5000)
print("toy moments:", T, flush=True)

# Actual cluster: positively oriented rectangle [-1/2,3/2] + i[12,27].
# Compute (2πi)^-1 ∮ v^j ζ'/ζ ds, v=(s-(1/2+20i))/(8i), j=0,...,4.
# Only interval arithmetic is used for certification. The log, exp and π
# enclosures below have explicit series remainders.
iv.dps = 35
F, C = iv.mpf, iv.mpc
unit = F([-1, 1])
box = C(unit, unit)
N, D, K = 32, 20, 14

def atan_inv(n):
    x = F(1)/n
    return sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(24)) + unit*x**49/49

pi = 16*atan_inv(5) - 4*atan_inv(239)

def small_log(y):
    t = (y-1)/(y+1)
    assert t >= 0 and t < F(34)/100
    return (2*sum(t**(2*k+1)/(2*k+1) for k in range(40))
            + F([0, 1])*3*t**81/81)

log2 = small_log(F(2))
def log_nat(n):
    j = n.bit_length()-1
    return j*log2 + small_log(F(n)/(2**j))

logs = {n: log_nat(n) for n in range(1,N+1)}
coeff = {n: [(-logs[n])**k/factorial(k) for k in range(D+1)]
         for n in range(1,N+1)}

def small_exp(z):
    t = z/256
    assert abs(t) < F(1)/2
    p = C(1)
    for k in range(32,0,-1):
        p = 1+t*p/k
    p += box*(F(2)/(2**33*factorial(33)))
    for _ in range(8):
        p = p*p
    return p

B = {}
for j in range(1,17):
    q = bernoulli(2*j)/factorial(2*j)
    B[j] = F(int(q.p))/int(q.q)

# On every closed unit disk about a panel midpoint, Re(s) >= -3/2,
# |s| < 30 and |s-1| > 1. In Euler–Maclaurin through B_32 use
# |B_32({x})|/32! <= 4/6^32, |s+k| <= 64 (0<=k<32), N^(5/2)<8192.
# Integrating x^(-Re(s)-32) from N to infinity gives error <= emerr.
# The same geometric bound on the lower Bernoulli terms, and the direct
# bounds on the sum, integral and half-endpoint terms, give |ζ| < 65536.
# Cauchy on radius 1 thus bounds each EM coefficient error by emerr and
# each exact Taylor coefficient in absolute value by 65536.
emerr = F(4*8192)/3**32
M = F(65536)

def zeta_jet(z):
    Z = [C(0) for _ in range(D+1)]
    Z[0] = C(1)
    for n in range(2,N+1):
        a = small_exp(-z*logs[n])
        t = [a*v for v in coeff[n]]
        if n < N:
            Z = [u+v for u,v in zip(Z,t)]
    # At this point t is the jet of N^(-s).
    last = C(0)
    for k in range(D+1):
        last = (N*t[k]-last)/(z-1)
        Z[k] += last+t[k]/2
    for b in range(31):
        w = z+b
        t = [(w*t[k]+(t[k-1] if k else 0))/N for k in range(D+1)]
        if b%2 == 0:
            Z = [u+v*B[1+b//2] for u,v in zip(Z,t)]
    return [u+box*emerr for u in Z]

center = C('0.5',20)
dv = C(0,'-0.125')
integrals = [C(0) for _ in range(5)]
panels = 0

def panel(a,b,depth=0):
    global panels
    z,h = (a+b)/2,(b-a)/2
    R = 3*abs(h)
    assert R <= F(3)/8
    Z = zeta_jet(z)
    mags = list(map(abs,Z))
    m = (mags[0] - sum(mags[k]*R**k for k in range(1,D+1))
         - M*R**(D+1)/(1-R))
    if not (m > F(1)/64):
        assert depth < 8, "could not certify a zero-free contour neighborhood"
        panel(a,z,depth+1)
        panel(z,b,depth+1)
        return
    panels += 1
    # m is a lower bound for |ζ| throughout the midpoint disk of radius R.
    der_bound = (sum(k*mags[k]*R**(k-1) for k in range(1,D+1))
                 + M*R**D*((D+1)-D*R)/(1-R)**2)
    A = []
    for k in range(K+1):
        A.append(((k+1)*Z[k+1]-sum(Z[l]*A[k-l] for l in range(1,k+1)))/Z[0])
    v = (z-center)*dv
    vmax = (abs(z-center)+R)/8
    # Integrate the midpoint Taylor polynomial exactly; Cauchy's bound on
    # the remaining coefficients gives a geometric tail with |h|/R=1/3.
    q = abs(h)/R
    hp = [C(1)]
    for _ in range(K):
        hp.append(hp[-1]*h)
    for j in range(5):
        val = 2*h*sum(A[k]*hp[k]/(k+1) for k in range(0,K+1,2))
        err = 2*abs(h)*(der_bound/m)*vmax**j*q**(K+1)/(1-q)
        integrals[j] += val + box*err
        A = [v*A[k]+(dv*A[k-1] if k else 0) for k in range(K+1)]

corners = [C('-0.5',12),C('1.5',12),C('1.5',27),C('-0.5',27)]
for a,b,n in zip(corners,corners[1:]+corners[:1],[8,60,8,60]):
    step = (b-a)/n
    for i in range(n):
        panel(a+i*step,a+(i+1)*step)

mom = [v*C(0,-1)/(2*pi) for v in integrals]
def micro(x):
    l,r = int(float(x.a)*10**6)-2,int(float(x.b)*10**6)+2
    assert F(l)/10**6 < x and x < F(r)/10**6
    return (l,r)

print("certified panels:",panels,"; |ζ| > 1/64 on boundary")
print("scaled contour moments (real, imaginary), units 10^-6:")
for j,z in enumerate(mom):
    print(j,micro(z.real),micro(z.imag))
    assert z.imag.a <= 0 and z.imag.b >= 0

# By residues S0 is an integer; symmetry s ↦ 1-conj(s) makes all moments real.
s0,s1,s2,s3,s4 = [z.real for z in mom]
assert s0 > F(5)/2 and s0 < F(7)/2
s0 = F(3)
d2 = s0*s2-s1**2
d3 = s0*(s2*s4-s3**2)-s1*(s1*s4-s2*s3)+s2*(s1*s3-s2**2)
print("leading minors, units 10^-6:",micro(s0),micro(d2),micro(d3))
assert d2 > 0 and d3 > 0
```
