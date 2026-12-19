```python
from decimal import Decimal as D, getcontext
from collections import Counter
import mpmath as mp

DEPTH = 16

def jets(s, q, qp, order):
    # q'' = s*q + 2*q^3. Coefficients are ordinary Taylor coefficients.
    a = [q, qp]
    b = []
    for i in range(order - 1):
        b.append(sum((a[j]*a[i-j] for j in range(i+1)), D(0)))
        cube = sum((a[j]*b[i-j] for j in range(i+1)), D(0))
        a.append((s*a[i] + (a[i-1] if i else 0) + 2*cube)
                 / ((i+1)*(i+2)))
    return a

def shift(a, h):
    y, dy = a[-1], D(0)
    for z in reversed(a[:-1]):
        dy, y = dy*h+y, y*h+z
    return y, dy

def log_second(a):
    # Differentiate the series quotient a'/a.
    v = []
    for i in range(len(a)-1):
        v.append(((i+1)*a[i+1] -
                  sum((a[j]*v[i-j] for j in range(1, i+1)), D(0))) / a[0])
    return [(i+1)*v[i+1] for i in range(len(v)-1)]

def curvatures(s, q, qp):
    m = 2*DEPTH
    a = jets(s, q, qp, m-1)
    sq = [sum((a[j]*a[i-j] for j in range(i+1)), D(0)) for i in range(m)]
    # H=(log F2)'=integral_s^infinity q^2; f=F2*H, not F2.
    H = [qp*qp-s*q*q-q**4] + [-sq[i]/(i+1) for i in range(m)]
    assert H[0] > 0
    c = [u-v for u,v in zip(sq, log_second(H))]
    out = []
    for r in range(1, DEPTH+1):
        # T(g)=g^2*c, c=-(log|g|)''. Its sign is exactly the sign of c.
        out.append(c[0])
        if r < DEPTH:
            c = [2*u-v for u,v in zip(c, log_second(c))]
    return out

def scan(digits, start, order, mesh):
    getcontext().prec = digits
    mp.mp.dps = digits+12
    s = D(start)
    q = D(mp.nstr(mp.airyai(start), digits))
    qp = D(mp.nstr(mp.airyai(start, 1), digits))
    points, data, states = [], [], []
    while True:
        if s <= 12:
            points.append(s)
            states.append((q, qp))
            data.append(curvatures(s, q, qp))
        if s == -10:
            break
        h = -D(1)/(8 if s > 12 else mesh)
        q, qp = shift(jets(s, q, qp, order), h)
        s += h
    points.reverse()
    data.reverse()
    states.reverse()
    first = [next((r for r,c in enumerate(row, 1) if c <= 0), 0) for row in data]
    print("precision/start/order/mesh", digits, start, order, mesh,
          "samples", len(points), "first nonpositive (0=none)", sorted(Counter(first).items()))
    print("q(-10), q(0), q(12):",
          *(f"{states[points.index(D(t))][0]:.20E}" for t in (-10,0,12)))
    for r in range(DEPTH):
        i = min(range(len(points)), key=lambda j: data[j][r])
        print("r", r+1, "negative samples", sum(row[r]<0 for row in data),
              "min curvature / 2^(r-1)", f"{data[i][r]/2**r:.14E}", "at", points[i])
    if any(first):
        r = min(v for v in first if v)
        hit = [row[r-1] < 0 for row in data]
        edges = []
        for i in range(len(points)-1):
            if hit[i] != hit[i+1]:
                base = points[i]
                a = jets(base, *states[i], order)
                lo, hi = base, points[i+1]
                for _ in range(44):
                    mid = (lo+hi)/2
                    val = curvatures(mid, *shift(a, mid-base))[r-1]
                    if (val < 0) == hit[i]:
                        lo = mid
                    else:
                        hi = mid
                edges.append((str(lo), str(hi)))
        print("earliest depth", r, "negative at left endpoint?", hit[0],
              "crossing brackets", edges)
    return {s: [float(c/2**r) for r,c in enumerate(row)] for s,row in zip(points,data)}

a = scan(85, 34, 86, 16)
b = scan(140, 46, 135, 32)
print("sign mismatches on shared samples:",
      sum((x<0)!=(y<0) for s in a for x,y in zip(a[s], b[s])))
print("max shared-sample difference divided by max(1,abs(value)):",
      max(abs(x-y)/max(1,abs(y)) for s in a for x,y in zip(a[s],b[s])))
```
