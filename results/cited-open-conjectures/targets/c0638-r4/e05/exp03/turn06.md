```python
from math import factorial, comb, isqrt
from fractions import Fraction
from mpmath import iv
import time

# Certify fixed-n masses by root-of-unity filtering. All numerical
# enclosures use outward-rounded binary interval arithmetic; no sign is
# taken from a floating-point point estimate.
iv.prec = 1792
L = 1024
M = 680
unit_error = iv.mpf([-1, 1])

def I(x):
    if isinstance(x, Fraction):
        return iv.mpf(x.numerator) / x.denominator
    return iv.mpf(x)

def floor_endpoint(t):
    sign, man, exp, bc = t
    assert bc >= 0
    return ((-man if sign else man) << exp if exp >= 0 else
            (-man if sign else man) >> -exp)

def floors(x, scale=10**24):
    return tuple(floor_endpoint(t) for t in (x*scale)._mpi_)

def power(z, m):
    w = iv.mpc(1)
    while m:
        if m & 1:
            w = w*z
        m >>= 1
        if m:
            z = z*z
    return w

def occupation(n, k):
    t = factorial(n-k)*comb(n,k)**2
    s = t
    for q in range(k,n):
        t, rem = divmod(-t*(n-q)*(2*q)*(2*q+1),
                        (q+1)**2*(q-k+1)*(q+k))
        assert not rem
        s += t
    return s

# Enclose exp(i*pi/L) by repeated half angles, with the positive roots.
c = I(0)
for _ in range(L.bit_length()-2):
    c = iv.sqrt((1+c)/2)
u = iv.mpc(c, iv.sqrt(1-c*c))

def experiment(n, ks):
    start = time.monotonic()
    t0 = isqrt(n)
    assert t0*t0 == n
    js = sorted({k+d for k in ks for d in (-1,0,1)})
    jset = set(js)
    sums = {j:I(0) for j in js}
    fact = factorial(n)
    normalizer = I(Fraction(fact, L*n**n))

    # Off the central arc, (2.8) bounds each |F_j-F_(j-1)| by
    # 2 exp(n - n sin^2(theta/2)). For H/L <= 1/8,
    # sin(pi H/L) >= 3 H/L, and n! exp(n)/n^n < 3 sqrt(n).
    H = 1
    while 9*n*H*H < 190*L*L:
        H += 1
    assert 8*H <= L
    arc = Fraction(6*t0, 2**190)

    # For p_j=P(n,j)/n!, the complete discrete sum equals p_j plus
    # nonnegative aliases at n+aL. Successive omitted terms in either
    # direction are bounded by a geometric series with ratio <= 1/2.
    assert 2*n**L < (n+L)**L and 2*(n-L)**L < n**L
    alias = 2*(Fraction(fact*n**L, factorial(n+L)) +
               Fraction(fact, factorial(n-L)*n**L))

    a = [I(1)]
    for p in range(1,M+1):
        a.append(a[-1]*n/(p*p))
    b = [v/(p+1) for p,v in enumerate(a)]
    assert 2*n < (M+2)**2
    tail = unit_error * (2*a[-1]*n/(M+1)**2)
    disk = iv.mpc(tail,tail)
    unit = iv.mpc(1)
    for h in range(H):
        z = unit*unit
        t = t0*unit
        w = power(z, (-n) % L)
        f,g = iv.mpc(a[-1]), iv.mpc(b[-1])
        for p in range(M-1,-1,-1):
            f,g = f*z+a[p], g*z+b[p]
        f,g = f+disk, t*(g+disk)  # I_0(2t), I_1(2t)
        prev, beta = iv.mpc(1), g/f
        ratio, detprev = f, iv.mpc(1)
        for j in range(1,js[-1]+1):
            det = detprev*ratio
            if j in jset:
                sums[j] += (1 if h==0 else 2)*((det-detprev)*w).real
            if j < js[-1]:
                v = 1-beta*beta
                prev,beta = beta,(j/t)*beta/v-prev
                ratio = ratio*v
                detprev = det
        unit = unit*u
    mass = {j:s*normalizer + unit_error*I(arc) - iv.mpf([0,1])*I(alias)
            for j,s in sums.items()}
    for j in js:
        assert floors(mass[j],10**30)[0] > 0
    A = {j:occupation(n,j) for j in js}
    print("n",n,"central nodes",2*H-1,"max alias floor(10^60*bound)",
          alias*10**60//1,"seconds",round(time.monotonic()-start,2),flush=True)
    for k in ks:
        ra = Fraction(A[k]**2, A[k-1]*A[k+1])
        rp = mass[k]*mass[k]/(mass[k-1]*mass[k+1])
        rv = rp/I(ra)
        vals = [floors(I(ra)-1), floors(rv-1), floors(rp-1)]
        print("k",k,"floors enclosing 10^24*(R(A)-1,R(v)-1,R(P)-1)",
              vals,flush=True)
        assert all(lo==hi for lo,hi in vals)
    print("certified floor(10^30 P(n,j)/n!)",
          [(j,floors(mass[j],10**30)) for j in js],flush=True)

experiment(2401,(82,83,88,89))
experiment(4096,(110,111,117,118))
```
