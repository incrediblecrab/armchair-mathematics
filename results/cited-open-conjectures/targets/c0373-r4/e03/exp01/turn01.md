```python
from decimal import Decimal as D, localcontext
from operator import mul
from time import monotonic
import mpmath as mp

Z, O = D(0), D(1)
J = 32

def dot(a, b):
    return sum(map(mul, a, b), Z)

def pii_jet(x, q, y, h, degree, tol=None):
    # q(x+h*t)/q(x) = sum a_i*t^i, y=q'/q; b is its square.
    a, b = [O, h*y], []
    h2, v = h*h, 2*q*q
    small = 0
    for i in range(degree + 1):
        m = (i+1)//2
        bi = 2*dot(a[:m], a[i:i-m:-1]) if m else Z
        if not i % 2:
            bi += a[i//2]**2
        b.append(bi)
        if i >= degree:
            break
        if i + 2 <= degree:
            cubic = dot(a[:i+1], b[::-1])
            prev = h*a[i-1] if i else Z
            a.append(h2*(x*a[i] + prev + v*cubic)/((i+1)*(i+2)))
            if tol is not None:
                small = small + 1 if abs(a[-1]) < tol else 0
                if small == 8:
                    return a, None
    if tol is not None:
        raise ArithmeticError(("step did not converge", x, degree))
    return a, b

def quotient(p, v):
    out = []
    for i, t in enumerate(p):
        out.append((t-dot(v[1:i+1], out[::-1]))/v[0])
    return out

def curvatures(x, q, y):
    _, b = pii_jet(x, q, y, O, 2*J+1)
    # R=F2'/F2=q'^2-x*q^2-q^4, R'=-q^2.
    # c0=q^2+(q^2/R)'. Normalize each subsequent jet by 2^j.
    u = [y*y-x-q*q] + [-b[i]/(i+1) for i in range(len(b)-1)]
    assert u[0] > 0
    w = quotient(b, u)
    d = [q*q*b[i]+(i+1)*w[i+1] for i in range(len(w)-1)]
    out = []
    for j in range(J+1):
        out.append(d[0])
        if d[0] <= 0 or j == J:
            break
        g = quotient([(i+1)*d[i+1] for i in range(len(d)-1)], d)
        d = [d[i]-(i+1)*g[i+1]/(1 << (j+1)) for i in range(len(g)-1)]
    return out

def scan(prec):
    with localcontext() as ctx:
        ctx.prec = prec
        x, h = D(64), -O/4
        with mp.workdps(prec+12):
            ai = mp.airyai(64)
            q = D(mp.nstr(ai, prec+6))
            y = D(mp.nstr(mp.airyai(64, 1)/ai, prec+6))
        rows = {}
        tol = D(10)**(-prec-3)
        while True:
            if x <= 40:
                rows[x] = curvatures(x, q, y)
            if x == -20:
                return rows
            a, _ = pii_jet(x, q, y, h, 480, tol)
            val = sum(a, Z)
            assert val > 0
            y = sum((i*t for i,t in enumerate(a)), Z)/(h*val)
            q *= val
            x += h

t0 = monotonic()
low = scan(105)
high = scan(165)
print("quarter-grid centers:", len(high), "seconds:", round(monotonic()-t0, 1))
print("first nonpositive (s,j,c_j/2^j):",
      [(str(x), len(v)-1, format(v[-1], ".14g")) for x,v in high.items() if v[-1] <= 0][:30])
print("same stopping orders:", all(len(low[x]) == len(v) for x,v in high.items()))
print("maximum absolute precision discrepancy:",
      format(max(abs(a-b) for x,v in high.items() for a,b in zip(low[x],v)), ".6E"))
print("j  samples  s_at_min  min(c_j/2^j)  s_at_max  max(c_j/2^j)")
for j in range(J+1):
    samples = [(v[j],x) for x,v in high.items() if j < len(v)]
    if samples:
        lo, xl = min(samples)
        hi, xh = max(samples)
        print(j, len(samples), xl, format(lo, ".16g"), xh, format(hi, ".16g"))
```
