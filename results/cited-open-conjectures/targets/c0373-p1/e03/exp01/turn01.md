```python
from decimal import Decimal as D, localcontext
from mpmath import mp

def painleve_jet(x, q, p, order):
    a, square = [q, p], []
    for j in range(order - 1):
        square.append(sum(a[i] * a[j-i] for i in range(j+1)))
        cube = sum(square[i] * a[j-i] for i in range(j+1))
        a.append((x*a[j] + (a[j-1] if j else 0) + 2*cube)
                 / ((j+1)*(j+2)))
    return a, square

def shift(a, h):
    y, p = a[-1], D(0)
    for c in reversed(a[:-1]):
        p, y = h*p + y, h*y + c
    return y, p

def log_second(a):
    # Taylor coefficients of (log |a|)'' from (log |a|)' = a'/a.
    w = []
    for j in range(len(a)-1):
        w.append(((j+1)*a[j+1] - sum(a[i]*w[j-i] for i in range(1, j+1)))
                 / a[0])
    return [(j+1)*w[j+1] for j in range(len(w)-1)]

def sign_factors(x, q, p, square):
    H = [p*p - x*q*q - q**4] + [-square[j]/(j+1) for j in range(32)]
    assert H[0] > 0
    # r_t = H_t / (2^(t-1) H_(t-1)^2), so its sign is the sign sought.
    r = [square[j]-v for j, v in enumerate(log_second(H))]
    out = [r[0]]
    for t in range(1, 16):
        r = [r[j]-v/(1 << t) for j, v in enumerate(log_second(r))]
        out.append(r[0])
    return out

def scan(prec, start, order, grid):
    with localcontext() as ctx:
        ctx.prec = prec
        with mp.workdps(prec+15):
            q, p = (D(mp.nstr(mp.airyai(start, derivative=j), prec+5))
                    for j in (0, 1))
        x = D(start)
        while x > 16:
            a, _ = painleve_jet(x, q, p, order)
            q, p = shift(a, -D(1)/8)
            x -= D(1)/8
        data = {}
        for i in range(16*grid, -12*grid-1, -1):
            x = D(i)/grid
            a, square = painleve_jet(x, q, p, order)
            data[x] = sign_factors(x, q, p, square)
            if i in (0, -12*grid):
                print(f"dps={prec} s={x} q={q:.20g} q'={p:.20g}", flush=True)
            q, p = shift(a, -D(1)/grid)
        return data

coarse = scan(85, 32, 72, 16)
fine = scan(130, 44, 100, 32)
print("t  min_normalized_sign_factor  s_at_min  negatives/sites  "
      "max_abs_change_on_shared_sites")
for t in range(16):
    s = min(fine, key=lambda x: fine[x][t])
    neg = sorted(x for x in fine if fine[x][t] < 0)
    error = max(abs(v[t]-fine[x][t]) for x, v in coarse.items())
    print(t+1, f"{fine[s][t]:.18g}", s, f"{len(neg)}/{len(fine)}",
          f"{error:.3e}")
    if neg:
        runs = []
        for x in neg:
            if runs and x-runs[-1][1] == D(1)/32:
                runs[-1][1] = x
            else:
                runs.append([x, x])
        print("negative grid runs:", [(str(a), str(b)) for a, b in runs])
print("sign disagreements on shared sites:",
      sum((v[t] > 0) != (fine[x][t] > 0)
          for x, v in coarse.items() for t in range(16)))
```
