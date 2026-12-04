```python
from fractions import Fraction as R
from math import factorial, lcm

# Enclose the first 31 theta integrals by rational quadrature. All interval
# endpoints in the node evaluations are integers in units of 2^-160.
Q = 1 << 160
N = 30
def ceildiv(a, b): return -((-a) // b)
def enc(x): return (Q*x.numerator//x.denominator, ceildiv(Q*x.numerator, x.denominator))
def mul(a,b):
    assert a[0] >= 0 and b[0] >= 0
    return (a[0]*b[0]//Q, ceildiv(a[1]*b[1],Q))
def scale(a,k): return (a[0]*k,a[1]*k)
def exp01(a):
    assert 0 <= a[0] <= a[1] <= Q
    lo = hi = tl = th = Q
    for k in range(1,37):
        tl = tl*a[0]//(Q*k)
        th = ceildiv(th*a[1],Q*k)
        lo += tl
        hi += th
    return lo, hi + ceildiv(2*Q,factorial(37))
def expneg(y):
    l,h = exp01((y[0]//1024,ceildiv(y[1],1024)))
    a = (Q*Q//h,ceildiv(Q*Q,l))
    for _ in range(10): a = mul(a,a)
    return a
def atan_inv(n):
    l = sum(R((-1)**k,(2*k+1)*n**(2*k+1)) for k in range(64))
    return l, l + R(1,129*n**129)
l5,h5 = atan_inv(5)
l239,h239 = atan_inv(239)
pi = enc(16*l5-4*h239)[0], enc(16*h5-4*l239)[1]

# Integrate the degree-16 interpolant on each panel of length 1/64.
weights = [R(0)]*2049
for i in range(17):
    p, den = [1], 1
    for j in range(17):
        if j != i:
            p = [a-j*b for a,b in zip([0]+p,p+[0])]
            den *= i-j
    w = sum(R(c*16**(k+1),k+1) for k,c in enumerate(p))/(1024*den)
    for panel in range(128): weights[16*panel+i] += w
assert sum(weights) == 2
W = lcm(*(w.denominator for w in weights))
weights = [int(W*w) for w in weights]

# g_k(t) = 4*y*(4*y-6)*exp(t/2-y)*(16t)^(2k)/(2k)!,
# y = pi*n²*exp(2t). t = j/1024. Integrate n=1,2 and 0<=t<=2.
L,H = [0]*(N+1),[0]*(N+1)
step = exp01(enc(R(1,2048)))
step4 = mul(mul(step,step),mul(step,step))
et, e4t = (Q,Q),(Q,Q)
for j,w in enumerate(weights):
    for n in (1,2):
        y = mul(scale(pi,n*n),e4t)
        b = (4*y[0]-6*Q,4*y[1]-6*Q)
        lo,hi = mul(mul(scale(y,4),b),mul(et,expneg(y)))
        for k in range(N+1):
            L[k] += w*(lo if w >= 0 else hi)
            H[k] += w*(hi if w >= 0 else lo)
            d = 4096*(2*k+1)*(2*k+2)
            lo,hi = lo*j*j//d, ceildiv(hi*j*j,d)
    et,e4t = mul(et,step),mul(e4t,step4)

D = 10**6
v = [(D*(l+h)+Q*W)//(2*Q*W) for l,h in zip(L,H)]
rounding = sum(max(abs(R(l,Q*W)-R(a,D)),abs(R(h,Q*W)-R(a,D)))
               for a,l,h in zip(v,L,H))

# Cauchy on |z-t|<=1/4: r=pi*n²*exp(2 Re z)>1, cos(2 Im z)>=7/8,
# |z|<=Re z+1/2. Thus |g_k(z)| <= 40*exp(8)/3^8 * r^11*exp(-7r/8)
# <= 40*11!*(8/7)^11. The real interpolation remainder on a panel is
# <= 10^10*(4/64)^17 per integrand.
assert 40*factorial(11)*R(8,7)**11 < 10**10
interp = (N+1)*4*10**10 * R(1,16)**17

# For ALL k together the integrand sum is <=16*p²*exp(41*t/2-p*exp(2t)).
# exp(2t)>=1+2t. For n>=3, 2p-41/2>=32; successive n^4 exp(-3n²)
# have ratio <=(4/3)^4 exp(-21)<1/2. For n=1,2 and t=2+u,
# p*exp(2t)>=150*(1+2u). Use exp(1)>27/10, exp(4)>50.
missing_n = 2*R(256*3**4,32)*R(10,27)**27
missing_t = R(2*4096,2**109)

# Positive coefficients, evaluation at w=63/32, and zeta(32)<2.
tail = R(2*32*31*factorial(15),3**16)*R(32,63)**(2*N+2)
err = rounding + interp + missing_n + missing_t + tail
print("coefficients of integer polynomial, denominator",D,":",v)
print("l1 error upper bound, units of 1e-9:",ceildiv(err.numerator*10**9,err.denominator))

def graeffe(v):
    r = [0]*len(v)
    for i,a in enumerate(v):
        for j in range(i%2,len(v),2):
            r[(i+j)//2] += a*v[j]*(-1 if j%2 else 1)
    return r
for round_id in (1,2):
    # ||G(F)-G(V)||_1 <= e*(2*||V||_1+e).
    err *= 2*R(sum(map(abs,v)),D) + err
    v,D = graeffe(v),D*D
    margin = R(2*abs(v[1])-sum(map(abs,v)),D) - err
    print("round",round_id,"certified dominance margin lower bound, units of 1e-6:",
          margin.numerator*10**6//margin.denominator)
assert margin > 1
```
