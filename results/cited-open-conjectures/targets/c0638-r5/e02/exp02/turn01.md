```python
from fractions import Fraction as F
from math import factorial, prod

def ceildiv(a, b):
    return -(-a // b)

# Uniform bounds: h >= H, n/h^2 <= 1/10, and g_j >= a(n-j).
H, a, density = 1024, F(5, 6), F(1, 10)
q = F(1, 6)
assert 1 - density/a > a
Dmax = 1 + 1/(a*(H+1)) + 2*density/a**2
tmax = density/a**2
h_delta = 1/(a**2*H) + 4*density/a**3
h_Ldiff = (1/(1-q)**2 - 1)/2
assert Dmax < 2 and tmax < q and h_delta < 1
assert h_Ldiff == F(11, 50) and h_Ldiff*(H+1) < H

umax = density/a
beta = 2/(a*(1-umax))  # B_r lower bound costs exp(-beta*n/h).
assert umax == F(3, 25) and beta == F(30, 11)
x = 2 + beta*density
# log z = 2 sum_{i>=0} w^(2i+1)/(2i+1), w=(z-1)/(z+1).
log2_lo = 2*sum(F(1, (2*i+1)*3**(2*i+1)) for i in range(3))
log10_lo = 3*log2_lo + F(2, 9)  # 10 = 2^3*(5/4)
assert x == F(25, 11) and log10_lo > x + F(1, 40)
assert 4*log2_lo > beta
k0 = H+1
assert 2*k0**3*40**k0 < 5*41**k0
assert F(40, 41)*F(k0+1, k0)**3 < 1
print("uniform certificates: Dmax, tmax, h*delta, h*Ldiff, log10_lo, log slack")
print(Dmax, tmax, h_delta, h_Ldiff, log10_lo, log10_lo-x-F(1,40))

# Independently enclose the actual three-bin ratio on the outer ray.
# All fixed-point lower endpoints round down and upper endpoints round up.
scale, depth, grid = 10**54, 40, 10**12
s2, s3 = scale**2, scale**3
d = [F(1)]
for i in range(1, depth+1):
    d.append(d[-1] + F((-1)**i, factorial(i)))

def hook_loss(n, k):
    """Upper bound on (U_{n-k}-P[n,k])/U_{n-k}, valid for 10n <= k^2."""
    if n < 2*k+2:
        return F(0)
    assert 10*n <= k*k
    # j<=n-k implies n-j>=k; sum_{v>=k} v^-2 <= 1/(k-1).
    # Thus exp(beta*n/(k-1)) < 2^ceil(4n/(k-1)).
    falling = prod(range(n-2*k-1, n-k+1))
    return F((4*n*n*falling) << ceildiv(4*n, k-1),
             (k*(k+1)*factorial(k+1))**2)

def enclose(m):
    n, k = 10*m*m, 10*m+1
    r = n-k
    t = {}
    gl = gu = (n-1)*scale
    for j in range(1, r+2):
        if j > 1:
            v, b = (n-j)*scale, (j-1)*s2
            gl, gu = v-ceildiv(b, gl), v-b//gu
        assert gl > 0 and gl*gl >= 6*j*s2
        if j >= r-depth-1:
            t[j] = (j*s3//(gu*gu), ceildiv(j*s3, gl*gl))

    def L(j):
        low = high = pl = pu = scale
        for i in range(1, depth+1):
            tl, tu = t[j-i+1]
            pl, pu = pl*tl//scale, ceildiv(pu*tu, scale)
            p, b = d[i].as_integer_ratio()
            low += p*pl//b
            high += ceildiv(p*pu, b)
        # d_i <= 1/2 for i>=2 and all t_j <= 1/6.
        return low, high + ceildiv(scale, 10*6**depth)

    lm, lc, lp = L(r-1), L(r), L(r+1)
    # B_r^2/(B_{r-1}B_{r+1}) = t_{r+1}/t_r.
    ul = F(t[r+1][0], t[r][1])*F(lc[0]**2, lm[1]*lp[1])
    uu = F(t[r+1][1], t[r][0])*F(lc[1]**2, lm[0]*lp[0])
    em, ec, ep = (hook_loss(n, z) for z in (k-1, k, k+1))
    assert 0 <= min(em, ec, ep) <= max(em, ec, ep) < 1
    lower, upper = ul*(1-ec)**2, uu/((1-em)*(1-ep))
    uniform = F((100*k-1)**2, 10000*k*(k-1))
    assert 1 < uniform < lower <= upper
    return n, k, uniform, lower, upper

def interval(lo, hi):
    return (lo.numerator*grid//lo.denominator,
            ceildiv(hi.numerator*grid, hi.denominator))

print("m n k uniform_lower [10^12*R] [10^12*k*(R-1)]")
for m in (103, 128, 206, 412):
    n, k, uniform, lo, hi = enclose(m)
    print(m, n, k, uniform, interval(lo, hi), interval(k*(lo-1), k*(hi-1)))
```
