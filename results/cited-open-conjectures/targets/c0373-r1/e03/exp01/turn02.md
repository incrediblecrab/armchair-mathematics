```python
from fractions import Fraction as F
from math import factorial, isqrt

# Certify the signs on the same grid using outward-rounded integer intervals.
B = 800
S = 1 << B
N = 112
J = 24
zero = (0, 0)
one = (S, S)

def ceildiv(a, b):
    return -((-a) // b)

def rat(x):
    return x.numerator*S // x.denominator, ceildiv(x.numerator*S, x.denominator)

def add(a, b):
    return a[0]+b[0], a[1]+b[1]

def neg(a):
    return -a[1], -a[0]

def sub(a, b):
    return a[0]-b[1], a[1]-b[0]

def times(a, n):  # nonnegative integer n
    return n*a[0], n*a[1]

def over(a, n):  # positive integer n
    return a[0]//n, ceildiv(a[1], n)

def mul(a, b):
    x, y = a
    z, w = b
    if x >= 0:
        l = x*z if z >= 0 else y*z
        u = y*w if w >= 0 else x*w
    elif y <= 0:
        l = x*w if w >= 0 else y*w
        u = y*z if z >= 0 else x*z
    elif z >= 0:
        l, u = x*w, y*w
    elif w <= 0:
        l, u = y*z, x*z
    else:
        l, u = min(x*w, y*z), max(x*z, y*w)
    return l >> B, -((-u) >> B)

def div(a, b):
    assert b[0] > 0
    return ((a[0]*S)//(b[1] if a[0] >= 0 else b[0]),
            ceildiv(a[1]*S, b[0] if a[1] >= 0 else b[1]))

def root(a):
    return isqrt(a[0]*S), 1+isqrt(a[1]*S)

def widen(a, e):
    return a[0]-e, a[1]+e

def mag(a):
    return max(-a[0], a[1])

def atan_inv(n):
    k = 185
    p = sum((F((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(k)), F(0))
    q = p + F((-1)**k, (2*k+1)*n**(2*k+1))
    return rat(min(p, q))[0], rat(max(p, q))[1]

pi = sub(times(atan_inv(5), 16), times(atan_inv(239), 4))
e0 = sum((F(1, factorial(i)) for i in range(161)), F(0))
e1 = e0 + F(2, factorial(161))
em = rat(1/e1**144)[0], rat(1/e0**144)[1]
scale = div(em, times(root(times(pi, 6)), 2))

def airy_factor(nu):
    # For K_nu(144), adjacent truncated expansions bracket the exact
    # normalized value: Taylor-expand (1+t/288)^(nu-1/2) in its Laplace integral.
    p = term = F(1)
    for k in range(1, 289):
        term *= (4*nu**2-(2*k-1)**2)/(8*k*144)
        q = p + term
        if k == 288:
            return rat(min(p, q))[0], rat(max(p, q))[1]
        p = q

# Hastings-McLeod data at x=36 differ from Ai,Ai' by at most exp(-432).
# In the Airy Volterra equation, K and |K_x| are <= exp(sqrt(t)*(t-x))
# for t>=x>=36 (constant-coefficient ODE comparison). If |q(t)|<=exp(-z_t),
# z_t=2*t^(3/2)/3, both corrections are bounded by
# integral_x^inf 2 exp(-t^(3/2)-x*sqrt(t)) dt < exp(-3*z_x).
# This bootstraps the assumed bound from infinity since Ai(x)<exp(-z_x)/2.
tail = mul(em, mul(em, em))[1]
y = widen(mul(scale, airy_factor(F(1, 3))), tail)
yp = widen(neg(times(mul(scale, airy_factor(F(2, 3))), 6)), tail)

def dot(a, b, i, start=0, stop=None):
    lo = hi = 0
    for k in range(start, i+1 if stop is None else stop):
        x, z = mul(a[k], b[i-k])
        lo += x
        hi += z
    return lo, hi

def jets(s, y, yp):
    q, u = [y, yp], []
    for i in range(N+1):
        half = times(dot(q, q, i, stop=(i+1)//2), 2)
        u.append(half if i % 2 else add(half, mul(q[i//2], q[i//2])))
        if i+2 <= N:
            v = add(mul(s, q[i]), times(dot(u, q, i), 2))
            q.append(over(add(v, q[i-1]) if i else v, (i+1)*(i+2)))
    return q, u

def backstep(s, q):
    # For the exact Taylor polynomial p of q, the ODE residual starts at
    # degree N-1. Bound its tail at h=1/8 using the coefficient norm at R=2.
    A = sum(mag(v) << i for i, v in enumerate(q))
    C = ceildiv((mag(s)+2*S)*A, S) + 2*ceildiv(A**3, S*S)
    res = ceildiv(C, 1 << (4*(N-1)))
    small = sum(ceildiv(mag(v), 1 << (3*i)) for i, v in enumerate(q))
    K = mag(s)+S//8 + 6*ceildiv((small+S)**2, S)
    assert K <= 112*S and res < S
    # While |q-p|<=1, its second derivative is bounded by K*|q-p|+res
    # (in unscaled units). K*h^2/2<=7/8, so both value and derivative
    # errors are <=res throughout the step, closing the bootstrap.
    b, g = q[-1], zero
    for a in reversed(q[:-1]):
        g, b = add(over(neg(g), 8), b), add(over(neg(b), 8), a)
    return widen(b, res), widen(g, res)

def quotient(a, b):
    out = []
    for i, ai in enumerate(a):
        out.append(div(sub(ai, dot(out, b, i, stop=i)), b[0]))
    return out

def curvature(s, yp, u):
    m = 2*J+2
    H = [sub(sub(mul(yp, yp), mul(s, u[0])), mul(u[0], u[0]))]
    H.extend(over(neg(u[i-1]), i) for i in range(1, m))
    ratio = quotient(u[:m], H)
    d = [add(u[i], times(ratio[i+1], i+1)) for i in range(m-1)]
    values = []
    for j in range(J+1):
        values.append(d[0])
        if d[0][0] <= 0 or j == J:
            break
        lp = quotient([times(d[i], i) for i in range(1, len(d))], d)
        d = [sub(d[i], over(times(lp[i+1], i+1), 1 << (j+1)))
             for i in range(len(d)-2)]
    return values

rows = {}
for t in range(288, -97, -1):
    s = (t*(S//8),)*2
    q, u = jets(s, y, yp)
    if t <= 96:
        rows[t] = curvature(s, yp, u)
    if t > -96:
        y, yp = backstep(s, q)

print("r | certified positive | unresolved | certified negative | "
      "bounds on 10^15 * minimum normalized curvature | unique minimizer (8s)")
for j in range(J+1):
    v = {t: a[j] for t, a in rows.items() if len(a) > j}
    if not v:
        break
    t0 = min(v, key=lambda t: v[t][1])
    lo = min(w[0] for w in v.values())
    hi = v[t0][1]
    pos = sum(w[0] > 0 for w in v.values())
    negs = [t for t, w in v.items() if w[1] < 0]
    unique = all(t == t0 or hi < w[0] for t, w in v.items())
    print(j+1, pos, len(v)-pos-len(negs), len(negs),
          (lo*10**15//S, ceildiv(hi*10**15, S)), t0 if unique else None)
    if negs:
        print("candidate coordinates (8s):", negs)
```
