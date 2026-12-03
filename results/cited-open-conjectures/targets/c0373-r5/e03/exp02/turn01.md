```python
import ctypes.util
from importlib.util import find_spec
from shutil import which
import mpmath as mp

mp.mp.dps = 100
print("exact-arithmetic backends:", {x: bool(find_spec(x)) for x in ("flint", "gmpy2")})
print("libraries:", {x: ctypes.util.find_library(x) for x in ("flint", "gmp")})
print("compiler:", which("g++"))

# Taylor-march the Hastings–McLeod solution q'' = s*q + 2*q^3.
# The Airy initial condition and the profile scan are for site selection only.
J, order = 18, 88
s, h = mp.mpf(26), -mp.mpf(1)/4
q, p = mp.airyai(s), mp.airyai(s, 1)
records = [[] for _ in range(J + 1)]

def log_second(c):
    w = []  # Taylor coefficients of c'/c
    for r in range(len(c) - 1):
        w.append(((r+1)*c[r+1] - sum(c[i]*w[r-i] for i in range(1, r+1))) / c[0])
    return [(r+1)*w[r+1] for r in range(len(w)-1)]

while s >= -9:
    c, sq = [q, p], []
    for r in range(order-1):
        sq.append(sum(c[i]*c[r-i] for i in range(r+1)))
        cubic = sum(c[i]*sq[r-i] for i in range(r+1))
        c.append((s*c[r] + (c[r-1] if r else 0) + 2*cubic) / ((r+1)*(r+2)))
    if s <= 10:
        # H=(log F)'=q'^2-s*q^2-q^4, H'=-q^2; f_0=F*H.
        d = 2*J + 5
        H = [p*p-s*q*q-q**4] + [-sq[r]/(r+1) for r in range(d)]
        assert H[0] > 0
        A = [sq[r]-v for r, v in enumerate(log_second(H))]
        for j in range(J+1):
            if A[0] <= 0:
                break
            B = [2*A[r]-v for r, v in enumerate(log_second(A))]
            records[j].append((s, -B[0], A[0]))
            A = B
    q = mp.polyval(c[::-1], h)
    p = mp.polyval([i*c[i] for i in range(order, 0, -1)], h)
    s += h

print("grid [-9,10], step 1/4: j, eligible sites, positive D sites, maximizing s, D=(log A_j)''-2*A_j, A_j")
for j, row in enumerate(records):
    if row:
        s0, D, A0 = max(row, key=lambda a: a[1])
        print(j, len(row), sum(d > 0 for _, d, _ in row),
              mp.nstr(s0, 6), mp.nstr(D, 12), mp.nstr(A0, 12))
```
