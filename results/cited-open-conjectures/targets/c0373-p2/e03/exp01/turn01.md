```python
from decimal import Decimal as D, getcontext
import mpmath as mp

J = 16

def qjet(s, q, v, order):
    # Ordinary Taylor coefficients of q and q^2; q'' = s*q + 2*q^3.
    a, b = [q, v], []
    for i in range(order + 1):
        b.append(sum(a[k] * a[i-k] for k in range(i+1)))
        if i <= order - 2:
            cube = sum(a[k] * b[i-k] for k in range(i+1))
            a.append((s*a[i] + (a[i-1] if i else 0) + 2*cube)
                     / ((i+1)*(i+2)))
    return a, b

def advance(a, step):
    y = dy = D(0)
    for t in reversed(a):
        dy, y = dy*step + y, y*step + t
    return y, dy

def log_second(p):
    # Compute (p'/p)' by formal series division, without taking logarithms.
    d = []
    for i in range(len(p)-1):
        d.append(((i+1)*p[i+1] - sum(p[k]*d[i-k] for k in range(1, i+1)))
                 / p[0])
    return [(i+1)*d[i+1] for i in range(len(d)-1)]

def curvatures(s, q, v):
    order = 2*J + 2
    _, b = qjet(s, q, v, order)
    # H=(log F_2)'=q'^2-s*q^2-q^4, H'=-q^2; density f=F_2*H.
    H = [v*v - s*b[0] - b[0]*b[0]] + [-b[i-1]/i for i in range(1, order+1)]
    assert H[0] > 0
    c = [b[i]-d for i, d in enumerate(log_second(H))]
    out = [c[0]]
    while len(out) <= J and c[0] > 0:
        c = [2*c[i]-d for i, d in enumerate(log_second(c))]
        out.append(c[0])
    return out

def scan(precision, start, subdivisions, order):
    getcontext().prec = precision
    mp.mp.dps = precision + 15
    s, step = D(start), -D(1)/subdivisions
    q = D(mp.nstr(mp.airyai(start), precision+8))
    v = D(mp.nstr(mp.airyai(start, derivative=1), precision+8))
    states, values = {}, {}
    while s >= -12:
        if s <= 32:
            states[s] = (q, v)
            values[s] = curvatures(s, q, v)
        if s == -12:
            break
        a, _ = qjet(s, q, v, order)
        q, v = advance(a, step)
        s += step
    return states, values

_, coarse = scan(94, 44, 8, 92)
states, fine = scan(136, 50, 16, 110)
grid = sorted(fine)
print("Numerical Tracy-Widom screen, not an integer LIS certificate.")
print("Independent runs: (digits, Airy start, mesh) = (94,44,1/8), (136,50,1/16)")
print("q(0), q'(0):", *(format(x, ".26g") for x in states[D(0)]))
print("j | evaluated | nonpositive | grid minimizer | minimum | max shared-grid discrepancy/(1+abs(value))")
first = None
for j in range(J+1):
    seen = [s for s in grid if len(fine[s]) > j]
    if not seen:
        print(j, 0)
        continue
    bad = [s for s in seen if fine[s][j] <= 0]
    arg = min(seen, key=lambda s: fine[s][j])
    shared = [s for s in coarse if min(len(coarse[s]), len(fine[s])) > j]
    err = max((abs(coarse[s][j]-fine[s][j])/(1+abs(fine[s][j]))
               for s in shared), default=D(0))
    print(j, len(seen), len(bad), arg, format(fine[arg][j], ".16g"), format(err, ".2E"))
    if bad and first is None:
        first = j

print("Shared-grid disagreements on first nonpositive depth:",
      sum((len(coarse[s]), coarse[s][-1] <= 0) !=
          (len(fine[s]), fine[s][-1] <= 0) for s in coarse))
if first is not None:
    print("First sampled nonpositive curvature j =", first,
          "; predicted L depth =", first+1)
    for left, right in zip(grid, grid[1:]):
        if (fine[left][first] <= 0) == (fine[right][first] <= 0):
            continue
        a, _ = qjet(left, *states[left], 92)
        lo, hi = left, right
        left_positive = fine[left][first] > 0
        for _ in range(42):
            mid = (lo+hi)/2
            c = curvatures(mid, *advance(a, mid-left))
            if len(c) <= first:
                print("Earlier curvature nonpositive within bracket:", mid, len(c)-1)
                break
            if (c[first] > 0) == left_positive:
                lo = mid
            else:
                hi = mid
        print("Numerical crossing bracket:", lo, hi,
              "positive-to-negative" if left_positive else "negative-to-positive")
else:
    print("No nonpositive curvature at the 705 fine-grid points through j=16.")
```
