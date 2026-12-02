```python
from decimal import Decimal as D, localcontext
import mpmath as mp

J = 24  # c_0 through c_24 test T^1 through T^25
Z = D(0)

def qjet(s, y, yp, degree):
    # Taylor coefficients of q and q^2, using q'' = s*q + 2*q^3.
    q, u = [y, yp], []
    for i in range(degree + 1):
        u.append(sum((q[k] * q[i-k] for k in range(i+1)), Z))
        if i + 2 <= degree:
            cube = sum((u[k] * q[i-k] for k in range(i+1)), Z)
            q.append((s*q[i] + (q[i-1] if i else Z) + 2*cube)
                     / ((i+1)*(i+2)))
    return q, u

def quotient(a, b):
    out = []
    for i, ai in enumerate(a):
        t = sum((out[k]*b[i-k] for k in range(i)), Z)
        out.append((ai-t)/b[0])
    return out

def curvatures(s, y, yp, u):
    # H=(log F_2)'=q'^2-s*q^2-q^4, H'=-q^2, f=F_2*H.
    # Thus c_0 = q^2 + (q^2/H)' without evaluating a tiny density.
    m = 2*J + 2
    H = [yp*yp - s*u[0] - u[0]*u[0]]
    assert H[0] > 0, (s, H[0])
    H.extend(-u[i-1]/i for i in range(1, m))
    ratio = quotient(u[:m], H)
    d = [u[i] + (i+1)*ratio[i+1] for i in range(m-1)]
    values = []
    for j in range(J+1):
        # d is the Taylor jet of c_j/2^j, with the same sign as c_j.
        values.append(d[0])
        if d[0] <= 0 or j == J:
            break
        logprime = quotient([i*d[i] for i in range(1, len(d))], d)
        d = [d[i] - (i+1)*logprime[i+1]/(1 << (j+1))
             for i in range(len(d)-2)]
    return values

def scan(digits, start, degree):
    with localcontext() as ctx, mp.workdps(digits+15):
        ctx.prec = digits
        y, yp = [D(mp.nstr(mp.airyai(start, derivative=i), digits+5))
                 for i in (0, 1)]
        out = {}
        # Integer coordinate t=8s; all mesh points and steps are exact dyadics.
        t = 8*start
        while t >= -96:
            s = D(t)/8
            q, u = qjet(s, y, yp, degree)
            if t <= 96:
                out[t] = curvatures(s, y, yp, u)
            if t == -96:
                break
            dt = 2 if t > 96 else 1
            h = -D(dt)/8
            b, deriv = q[-1], Z
            for a in reversed(q[:-1]):
                deriv, b = deriv*h+b, b*h+a
            y, yp = b, deriv
            t -= dt
        return out

a = scan(80, 36, 90)
print("80-digit scan complete; first nonpositive grid points:",
      sum(v[-1] <= 0 for v in a.values()), flush=True)
b = scan(160, 54, 156)
assert set(a) == set(b) == set(range(-96, 97))
print("r | points reaching r | nonpositive | min(c_{r-1}/2^(r-1)) | s at min | max scaled discrepancy")
for j in range(J+1):
    ts = [t for t in sorted(b) if len(b[t]) > j]
    if not ts:
        break
    tmin = min(ts, key=lambda t: b[t][j])
    neg = [t for t in ts if b[t][j] <= 0]
    diffs = [abs(a[t][j]-b[t][j])/max(D(1), abs(b[t][j]))
             for t in ts if len(a[t]) > j]
    print(j+1, len(ts), len(neg), format(b[tmin][j], ".16g"),
          D(tmin)/8, format(max(diffs), ".2E") if diffs else "NA")
    if neg:
        print("  first nonpositive at this order, coordinates 8s:", neg)
bad = [t for t in sorted(b)
       if [x > 0 for x in a[t]] != [x > 0 for x in b[t]]]
print("Sign-history disagreements between precisions (8s):", bad)
```
