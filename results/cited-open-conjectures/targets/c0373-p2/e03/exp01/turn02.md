```python
from fractions import Fraction
from math import isqrt

# Certify the signs at the same 705 grid points using integer interval arithmetic.
# A pair (m,e) encloses [(m-e)/S,(m+e)/S].
W = 1280
S = 1 << W
ZERO, ONE = (0, 0), (S, 0)

def bounds(lo, hi):
    m = (lo + hi) // 2
    return m, hi - m

def hull(a, b):
    return bounds(min(a[0]-a[1], b[0]-b[1]), max(a[0]+a[1], b[0]+b[1]))

def mag(a):
    return abs(a[0]) + a[1]

def add(a, b):
    return a[0]+b[0], a[1]+b[1]

def sub(a, b):
    return a[0]-b[0], a[1]+b[1]

def scale(a, k):
    return a[0]*k, a[1]*abs(k)

def divi(a, k):
    assert k > 0
    z, rem = divmod(a[0], k)
    return z, (a[1]+rem+k-1)//k

def mul(a, b):
    m, e = a
    n, f = b
    return (m*n >> W), ((abs(m)*f + (abs(n)+f)*e) >> W)+2

def ratio(a, b):
    m, e = a
    n, f = b
    den = abs(n)-f
    assert den > 0, "denominator interval contains zero"
    z = (m*S)//n
    return z, (abs(m*S-z*n)+e*S+abs(z)*f+den-1)//den

def root(a):
    assert a[0] > a[1]
    return bounds(isqrt((a[0]-a[1])*S), isqrt((a[0]+a[1])*S)+1)

def rational(x):
    m, r = divmod(x.numerator*S, x.denominator)
    return m, int(r != 0)

def ataninverse(k, terms):
    val = sum((Fraction((-1)**i, (2*i+1)*k**(2*i+1)) for i in range(terms)),
              Fraction(0))
    nxt = val + Fraction((-1)**terms, (2*terms+1)*k**(2*terms+1))
    return hull(rational(val), rational(nxt))

def airy49():
    pi = sub(scale(ataninverse(5, 290), 16), scale(ataninverse(239, 88), 4))
    # exp(-686/3) from the alternating series at -686/(3*512).
    term = total = ONE
    for i in range(1, 221):
        term = divi(scale(term, -343), 768*i)
        old, total = total, add(total, term)
    ex = hull(old, total)
    for _ in range(9):
        ex = mul(ex, ex)
    pref = ratio(ex, scale(root(scale(pi, 7)), 2))
    def bessel(p):
        # K_{p/3}(686/3) divided by its leading factor. Consecutive
        # partial sums bracket it: expand (1+t)^(p/3-1/2) in the
        # positive Laplace integral; its Taylor remainder has fixed sign.
        term = total = ONE
        for i in range(1, 201):
            term = divi(scale(term, 4*p*p-9*(2*i-1)**2), 16464*i)
            old, total = total, add(total, term)
        return hull(old, total)
    return mul(pref, bessel(1)), scale(mul(pref, bessel(2)), -7)

def dot(a, b, i, start=0):
    m = e = 0
    for k in range(start, i+1):
        u, r = a[k]
        v, t = b[i-k]
        m += u*v
        e += abs(u)*t + (abs(v)+t)*r
    return (m >> W), (e >> W)+2

def jet(x16, q, v, degree, direction, den):
    # q(x + direction*z/den); x=x16/16.
    a = [q, divi(scale(v, direction), den)]
    b = []
    for i in range(degree+1):
        b.append(dot(a, a, i))
        if i <= degree-2:
            rhs = add(divi(scale(a[i], x16), 16), scale(dot(a, b, i), 2))
            if i:
                rhs = add(rhs, divi(scale(a[i-1], direction), den))
            a.append(divi(rhs, den*den*(i+1)*(i+2)))
    return a, b

def advance(x16, q, v, degree=120):
    assert mag(q) <= 4*S and mag(v) <= 32*S and abs(x16) <= 49*16
    a, _ = jet(x16, q, v, degree, -1, 16)
    # The unscaled Taylor coefficients satisfy |q_i| <= 4*8^i:
    # 4^2 + (49+1/8)/2 < 8^2, so the PII recurrence gives induction.
    # In the scaled variable, this becomes 4*2^-i. Improve the factor
    # 4 to B for i>=K. Beyond degree, every cubic convolution term
    # has at least one index >=K; the same induction propagates B.
    K = degree//3
    B = max(mag(a[i]) << i for i in range(K, degree+1))
    tail = (B + (1 << degree)-1) >> degree
    nq = (sum(z for z, _ in a), sum(e for _, e in a)+tail)
    nv = (-16*sum(i*z for i, (z, _) in enumerate(a)),
          16*(sum(i*e for i, (_, e) in enumerate(a))+(degree+2)*tail))
    return nq, nv

def logsecond(p):
    d = []
    for i in range(len(p)-1):
        d.append(ratio(sub(scale(p[i+1], i+1), dot(p, d, i, 1)), p[0]))
    return [scale(d[i+1], i+1) for i in range(len(d)-1)]

def curvature_boxes(x16, q, v):
    _, b = jet(x16, q, v, 34, 1, 1)
    H0 = sub(sub(mul(v, v), divi(scale(b[0], x16), 16)), mul(b[0], b[0]))
    assert H0[0] > H0[1]
    H = [H0] + [divi(scale(b[i-1], -1), i) for i in range(1, 35)]
    c = [sub(u, w) for u, w in zip(b, logsecond(H))]
    out = []
    for j in range(17):
        out.append(c[0])
        if c[0][0] <= c[0][1] or j == 16:
            break
        c = [sub(scale(u, 2), w) for u, w in zip(c, logsecond(c))]
    return out

a, v = airy49()
assert mag(a) < S >> 325 and mag(v) < S >> 321
# For the Hastings-McLeod solution write q=Ai*w, w(+infinity)=1.
# (Ai^2 w')'=2 Ai^4 w^3. On any tail with |w|<=2,
# Ai(t)/Ai(x)<=exp(-sqrt(x)*(t-x)) gives |w'|<=4 Ai(x)^2/sqrt(x)
# and |w-1|<=2 Ai(x)^2/x. This bootstraps |w|<=2 down to x=49.
# The resulting errors for both q(49) and q'(49) are <2^-968.
pad = S >> 968
q, v = (a[0], a[1]+pad), (v[0], v[1]+pad)
rows = {}
for x16 in range(49*16, -12*16-1, -1):
    if x16 <= 32*16:
        rows[x16] = curvature_boxes(x16, q, v)
        if len(rows[x16]) < 17 or rows[x16][-1][0] <= rows[x16][-1][1]:
            print("Unresolved box at s =", Fraction(x16,16),
                  "j =", len(rows[x16])-1, flush=True)
            break
    if x16 != -12*16:
        q, v = advance(x16, q, v)

print("Points reached:", len(rows), "of 705")
for j in range(17):
    boxes = [(x, row[j]) for x, row in rows.items() if len(row) > j]
    if not boxes:
        continue
    lower = min(m-e for _, (m,e) in boxes)
    upper = min(m+e for _, (m,e) in boxes)
    arg, (m0,e0) = min(boxes, key=lambda item: sum(item[1]))
    unique = all(x == arg or m-e > m0+e0 for x, (m,e) in boxes)
    print("j", j, "certified positive", sum(m>e for _,(m,e) in boxes),
          "min floor(10^12*c_j) bounds", lower*10**12//S, upper*10**12//S,
          "unique grid minimizer", str(Fraction(arg,16)) if unique else "unresolved")
```
