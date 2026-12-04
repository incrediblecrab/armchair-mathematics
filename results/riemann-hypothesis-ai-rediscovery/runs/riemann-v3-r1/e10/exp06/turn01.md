```python
from fractions import Fraction as Q
from functools import lru_cache
from sympy import primerange

S = 10**12
def floorq(x): return x.numerator // x.denominator
def ceilq(x): return -floorq(-x)
def box(l, h): return Q(floorq(S*l), S), Q(ceilq(S*h), S)
def show(l, h): return floorq(S*l), ceilq(S*h)

# Alternating arctangent series and Machin's identity.
def atan_box(k):
    t = Q(1, k)
    l = sum((-1)**j*t**(2*j+1)/(2*j+1) for j in range(12))
    return l, l+t**25/25
u, U = atan_box(5)
v, V = atan_box(239)
pl, pu = box(16*u-4*V, 16*U-4*v)

# log y = 2 atanh(t), t=(y-1)/(y+1). Bound the omitted
# positive terms by replacing their denominators by 33.
def series(t):
    assert 0 <= t <= Q(1,3)
    l = 2*sum(t**(2*j+1)/(2*j+1) for j in range(16))
    return l, l+2*t**33/(33*(1-t*t))
l2, u2 = series(Q(1,3))
@lru_cache(None)
def log_box(x):
    x = Q(x)
    assert x >= 1
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if 2**k > x: k -= 1
    y = x / 2**k
    l, h = series((y-1)/(y+1))
    return box(k*l2+l, k*u2+h)

al, au = log_box(96/pu**2)[0], log_box(96/pl**2)[1]
bl, bu = log_box(1920/pu**4)[0], log_box(1920/pl**4)[1]
print("Endpoints as integers in units of 10^-12:")
print("pi, a, b:", show(pl,pu), show(al,au), show(bl,bu))

def d_box(N):
    l, h = 0, 0
    for p in primerange(2, N+1):
        lp, up = log_box(p)
        n = p
        while n <= N:
            l += floorq(S*3*lp/n**2)
            h += ceilq(S*3*up/n**2)
            n *= p
    # Lambda(n) <= log(n); log(x)/x^2 decreases for x >= N.
    return box(Q(l,S), Q(h,S) + 3*(log_box(N)[1]+1)/N)

# det = C + K*d - H*d^2, expanded about the midpoint of the d enclosure.
r = Q(2,5)
g = 1-r*r
sl, su = al+bl, au+bu
tl, tu = bl-au, bu-al
assert tl > 0 and r**4*sl**2 > tu**2
Cl, Cu = 2*al/g*(r**4*sl**2-tu**2), 2*au/g*(r**4*su**2-tl**2)
Kl, Ku = 2*r*sl*tl, 2*r*su*tu
Hl, Hu = 2*bl*r**2/g, 2*bu*r**2/g
for N in (8, 4096):
    dl, du = d_box(N)
    m, e = (dl+du)/2, (du-dl)/2
    err = max(abs(Kl-2*Hu*m), abs(Ku-2*Hl*m))*e
    lo = Cl+Kl*m-Hu*m*m-err-Hu*e*e
    hi = Cu+Ku*m-Hl*m*m+err
    minor = (4*al**2-du**2, 4*au**2-dl**2)
    assert minor[0] > 0 and lo > 0
    print("N =", N, "d:", show(dl,du), "leading 2x2:", show(*minor),
          "det:", show(lo,hi))
```
