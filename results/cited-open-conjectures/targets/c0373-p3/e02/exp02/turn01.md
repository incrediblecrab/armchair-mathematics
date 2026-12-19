```python
from mpmath import mp

mp.dps = 90
J, order = 22, 76
h = mp.mpf(-1) / 8

def painleve_jet(x, q, qp):
    a, b = [q, qp], []
    for n in range(order - 1):
        b.append(sum(a[i] * a[n-i] for i in range(n+1)))
        cubic = sum(a[i] * b[n-i] for i in range(n+1))
        a.append((x*a[n] + (a[n-1] if n else 0) + 2*cubic)
                 / ((n+1)*(n+2)))
    return a, b

def log_second(a):
    # Taylor coefficients of (log a)'' from a * (log a)' = a'.
    d = []
    for n in range(len(a)-1):
        d.append(((n+1)*a[n+1] - sum(a[i]*d[n-i] for i in range(1,n+1))) / a[0])
    return [(n+1)*d[n+1] for n in range(len(d)-1)]

def curvatures(x, a, b):
    # u' = -q^2 and u = (q')^2 - x*q^2 - q^4.
    u = [a[1]**2 - x*b[0] - b[0]**2]
    u.extend(-b[n-1]/n for n in range(1, 2*J+3))
    c = [v-w for v,w in zip(b, log_second(u))]
    out = []
    for j in range(J+1):
        out.append(c[0])
        if c[0] <= 0 or j == J:
            break
        c = [2*v-w for v,w in zip(c, log_second(c))]
    return out

x = mp.mpf(32)
q, qp = mp.airyai(x), mp.airyai(x, 1)
grid = []
while x >= -mp.mpf("8.5"):
    a, b = painleve_jet(x, q, qp)
    if -8 <= x <= 8:
        grid.append((x, curvatures(x, a, b)))
    if x == 0:
        print("Painleve check at zero: q, q' =", mp.nstr(q, 25), mp.nstr(qp, 25))
    q = mp.polyval(a[::-1], h)
    qp = mp.polyval([i*a[i] for i in range(len(a)-1, 0, -1)], h)
    x += h

print("Continuum screen only; negative kappa_j predicts failure of L^(j+1).")
print("j   argmin_on_grid   min_kappa_j   min_kappa_j/2^j   negative_sites / eligible")
for j in range(J+1):
    vals = [(row[j], x) for x,row in grid if len(row) > j]
    if not vals:
        break
    v, x = min(vals)
    neg = sorted(x for w,x in vals if w < 0)
    print(j, mp.nstr(x, 6), mp.nstr(v, 12), mp.nstr(v/2**j, 12),
          len(neg), "/", len(vals))
    if neg:
        for m in (3, 4, 5):
            ell = max(-8*m, min(8*m, int(mp.floor(m*x + 1))))
            print("nearest lattice target: m,n,k,depth =", m, m**6, 2*m**3+ell, j+1)
        break
```
