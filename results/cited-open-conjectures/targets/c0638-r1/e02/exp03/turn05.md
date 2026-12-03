```python
from mpmath import iv

# Compute the limiting comparison for the same fixed-size gaps:
# L = f(0)^2*kappa(0). Use outward intervals for the Airy initialization,
# then integer interval arithmetic for the Hastings-McLeod equation.
iv.dps = 100
X, H, P = 22, 32, 66
D = 1 << 420
zero = (0, 0)

def dyadic(v):
    w = D*v
    return int(w.a)-1, int(w.b)+1

def real(v):
    return iv.mpf(list(v))/D

def hull(a, b):
    return iv.mpf([min(a.a, b.a), max(a.b, b.b)])

def add(a, b):
    return a[0]+b[0], a[1]+b[1]

def sub(a, b):
    return a[0]-b[1], a[1]-b[0]

def times(a, j):
    assert j >= 0
    return j*a[0], j*a[1]

def div(a, j):
    assert j > 0
    return a[0]//j, -((-a[1])//j)

def dot(a, b, r):
    lo = hi = 0
    for i in range(r+1):
        x, y = a[i]
        u, v = b[r-i]
        ends = (x*u, x*v, y*u, y*v)
        lo += min(ends)
        hi += max(ends)
    return div((lo, hi), D)

# Positive-axis Airy expansions: the exact normalized quantity is between
# consecutive partial sums, by the signed remainder used in Lemma 3.13.
x = iv.mpf(X)
zeta = 2*x*iv.sqrt(x)/3
term = A = B = iv.mpf(1)
for r in range(1, 42):
    term = -term*(6*r-5)*(6*r-1)/(72*r*zeta)
    oldA, oldB = A, B
    A += term
    B += term*(6*r+1)/(1-6*r)
pref = iv.exp(-zeta)/(2*iv.sqrt(iv.pi))
fourth = iv.sqrt(iv.sqrt(x))
ai = pref*hull(oldA, A)/fourth
minus_aip = pref*hull(oldB, B)*fourth
eps = iv.mpf([0, (2*ai**2/x).b])
y = dyadic(ai*(1+eps))           # q(X)
z = dyadic(minus_aip*(1+3*eps))  # -q'(X), Lemma 3.13
u = dyadic(iv.mpf([0, (2*ai**2/iv.sqrt(x)).b]))
ell = dyadic(iv.mpf([-(ai**2/x).b, 0]))  # log F(X)

# Taylor remainders for a step of length 1/32. At every center in [0,22],
# |q|,|q'|<1: q''>=0, q'(infinity)=0, and
# q'(0)^2=q(0)^4+u(0)<1 by (2.17) and the bounds before Lemma 2.1.
# For q(x-t) the absolute t^r coefficient is <=4^r by induction:
# 22+1/4+(r+1)(r+2) <= 16(r+1)(r+2) in the q'' recurrence.
# The same majorant at the intermediate Taylor-remainder point bounds
# the step errors for y,z,u,ell by 4(P+2)*(4/32)^(P+1).
err = -((-4*(P+2)*D)//8**(P+1))
def widen(a):
    return a[0]-err, a[1]+err

for j in range(X*H, 0, -1):
    # a_r, b_r enclose coefficients of q((j-t)/H) and its square.
    a, b = [y, div(z, H)], []
    unext, lnext = u, sub(ell, div(u, H))
    for r in range(P):
        b.append(dot(a, a, r))
        cubic = dot(b, a, r)
        lin = sub(times(a[r], j), a[r-1] if r else zero)
        a.append(div(add(lin, times(cubic, 2*H)),
                     H**3*(r+1)*(r+2)))
        unext = add(unext, div(b[r], H*(r+1)))
        if r < P-1:
            lnext = sub(lnext, div(b[r], H**2*(r+1)*(r+2)))
    y = widen(tuple(sum(v[i] for v in a[:P+1]) for i in (0, 1)))
    z = widen(tuple(H*sum(r*v[i] for r, v in enumerate(a)) for i in (0, 1)))
    u, ell = widen(unext), widen(lnext)

y, z, u, ell = map(real, (y, z, u, ell))
F = iv.exp(ell)
f = F*u
# -(log f)'' = q^2 + q^4/u^2 + 2*q*q'/u; here z=-q'.
L = F**2*(y**2*u**2 + y**4 - 2*u*y*z)
kappa = L/f**2
assert L.a > 0

def exact_floor(v, digits):
    w = 10**digits*v
    assert w.a > 0 and int(w.a) == int(w.b)
    return int(w.a)

for name, v in (("f(0)", f), ("kappa(0)", kappa), ("limiting scaled gap", L)):
    print("floor(10^15 * %s) =" % name, exact_floor(v, 15))

# Compare to the fixed-size coefficient enclosures already computed, not
# to Poissonized gaps. Output rational endpoints in units of 10^-6.
for m, sl, su, rl, ru in [
    (3, 5113514135491, 5113514135492, 92521704680163, 92521704680164),
    (8, 4378091841, 4378514929, 12644676056, 12645904533),
    (16, 4007060919, 4009132494, 3140849088, 3142475290),
    (24, 3869132686, 3875196268, 1392278228, 1394461655),
]:
    unit = 10**(15 if m == 3 else 12)
    scaled = iv.mpf([sl, su])/unit
    relative = iv.mpf([rl, ru])/unit
    def bounds6(v):
        w = 10**6*v
        return int(w.a)-1, int(w.b)+1
    print("m =", m, "| scaled gap / limit:", bounds6(scaled/L),
          "| m^2*C:", bounds6(-m*m*iv.log(1-relative)),
          "(endpoints in millionths)")
```
