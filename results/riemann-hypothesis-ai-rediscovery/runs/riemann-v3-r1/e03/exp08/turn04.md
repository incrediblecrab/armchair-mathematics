```python
from fractions import Fraction as Q
from math import factorial

# xi(1/2+z) = 1/2 + (z^2-1/4) *
#   2 integral_0^infty psi(exp(2u)) exp(u/2) cosh(zu) du,
# psi(x) = sum_{n>=1} exp(-pi*n^2*x).
# Enclose the actual folded Hankel determinant and the same Toeplitz test
# as for the quartet. All endpoints and Riemann sums below are rational.
D, N = 1 << 96, 1 << 17
def ceildiv(a, b):
    return -((-a) // b)

def atan_bounds(q):
    s = sum((Q((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(18)), Q(0))
    return s, s + Q(1, 37*q**37)
a, b = atan_bounds(5), atan_bounds(239)
pl = (16*a[0]-4*b[1])*D // 1
ph = -((-16*a[1]+4*b[0])*D // 1)

def expneg(xl, xh):
    # Input and output in fixed-point units 1/D.
    if xl >= 80*D:
        return 0, D >> 80
    assert 0 <= xl <= xh <= 128*D
    lo = hi = D
    for k in range(16, 0, -1):
        den = (D << 10)*k
        lo, hi = D-ceildiv(xh*hi, den), D-xl*lo//den
    # Degree 16 upper sum at x/1024; first omitted term < 1/D.
    lo -= 1
    assert lo > 0
    for _ in range(10):
        lo, hi = lo*lo//D, ceildiv(hi*hi, D)
    return lo, hi

h = Q(1, N)
e = sum(h**j/factorial(j) for j in range(9))
stepL = e*D // 1
stepH = -(-(e+2*h**9/factorial(9))*D // 1)

def endpoint(j, el, eh):
    # exp(u/2) in [el,eh]/D, with u = 2j/N.
    u = 2*j*D//N
    e2l, e2h = el*el//D, ceildiv(eh*eh, D)
    e4l, e4h = e2l*e2l//D, ceildiv(e2h*e2h, D)
    sl = sh = 0
    for n in range(1, 5):
        l, r = expneg(n*n*e4l*pl//D, ceildiv(n*n*e4h*ph, D))
        sl += l
        sh += r
    wl, wh = [0]*7, [0]*7
    l = r = D
    for k in range(7):
        if k % 2 == 0:
            wl[k//2], wh[k//2] = 2*el*l//D, ceildiv(2*eh*r, D)
        if k <= 2:
            sign = (-1)**k
            wl[4+k] = (e2l+sign*D)*l//D
            wh[4+k] = ceildiv((e2h+sign*D)*r, D)
        l, r = u*l//((k+1)*D), ceildiv(u*r, (k+1)*D)
    return sl, sh, wl, wh

el = eh = D
sl, sh, wl, wh = endpoint(0, el, eh)
lower, upper = [0]*7, [0]*7
for j in range(1, N+1):
    el, eh = el*stepL//D, ceildiv(eh*stepH, D)
    tl, th, vl, vh = endpoint(j, el, eh)
    # psi decreases, while all seven nonnegative weights increase.
    for k in range(7):
        lower[k] += tl*wl[k]
        upper[k] += sh*vh[k]
    sl, sh, wl, wh = tl, th, vl, vh

# Each weight is <= 2 exp(2u). On [0,2] the omitted n>=5 sum
# is < 2 exp(-75). On u>=2 use exp(2u)>=32(1+2(u-2)):
# psi(exp(2u)) <= 2 exp(-96-192(u-2)). Combined integral error < 2^-60.
A = [(Q(2*l, N*D*D), Q(2*r, N*D*D)+Q(1, 2**60))
     for l, r in zip(lower, upper)]
def point(x): return Q(x), Q(x)
def add(a,b): return a[0]+b[0], a[1]+b[1]
def sub(a,b): return a[0]-b[1], a[1]-b[0]
def mul(a,b):
    e = [x*y for x in a for y in b]
    return min(e), max(e)
def scale(t,a): return mul(point(t),a)
def ratio(a,b):
    assert b[0] > 0
    return mul(a,(1/b[1],1/b[0]))

# F(y)/F(0) = 1+r1*y+r2*y^2+r3*y^3+...
f0 = sub(point(Q(1,2)), scale(Q(1,4), A[0]))
r1, r2, r3 = [ratio(sub(A[j-1], scale(Q(1,4), A[j])), f0) for j in (1,2,3)]
det = sub(add(mul(mul(r1,r1),r2), scale(3,mul(r1,r3))), scale(4,mul(r2,r2)))

# xi(1+h)/xi(1) = 1+c1*h+c2*h^2+c3*h^3+...
c1, c2, c3 = scale(2,A[4]), scale(2,add(A[4],A[5])), scale(2,add(A[5],A[6]))
d1 = c1
d2 = sub(c2,scale(Q(1,2),mul(c1,c1)))
d3 = add(sub(c3,mul(c1,c2)), scale(Q(1,3),mul(c1,mul(c1,c1))))
# Substitute h=w/(1-w) in log(xi(1+h)/xi(1)).
# For v=(5,-6,5), q=462*lambda_1-220*lambda_2+50*lambda_3.
q = add(sub(scale(172,d1),scale(140,d2)),scale(150,d3))

for name, (l,r) in [("xi(1/2)",f0),("actual Hankel det",det),("actual Toeplitz vTv",q)]:
    print(name, "in 10^-18 *", (l*10**18//1, -(-r*10**18//1)))
```
