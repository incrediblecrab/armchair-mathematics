```python
from fractions import Fraction

m = 305
J = [*range(1, m + 1), 2*m - 1, 3*m - 1]
D = 5*m*m - 5*m + 4

def selected_point(lam):
    # Least h at which the preceding multiple m-5 no longer qualifies.
    def qualifies(h, r):
        return h * (h-1)**(5*r) <= lam * h**(5*r)

    lo, hi = 2, 4
    while qualifies(hi, m-5):
        lo, hi = hi, 2*hi
    while hi - lo > 1:
        mid = (lo + hi)//2
        if qualifies(mid, m-5):
            lo = mid
        else:
            hi = mid
    h = hi
    assert qualifies(h, m) and not qualifies(h, m-5)

    scale = 1 << 64
    terms = []
    for j in J:
        p = (h-1)**j
        terms.append((j*p, h**j - p))
    lower = sum(scale*u//v for u, v in terms)
    t = lower//scale
    if lower + len(J) > (t+1)*scale:
        t = sum(Fraction(u, v) for u, v in terms).__floor__()
    assert 2 <= t <= D-2

    # Exact floor of 1000 times the active mass sum_j z^(5m+j).
    mass1000 = 1000*(h-1)**(5*m+1)*(h**m - (h-1)**m)//h**(6*m)
    return lam, h, t, mass1000

points = [selected_point(lam) for lam in (8, 16, 32, 64, 128)]
print("n=61; (lambda,h,t,floor(1000*active_mass)):", points, flush=True)

T = max(t for _, _, t, _ in points)
minus = [1, -2, 1] + [0]*(T-2)
for j in J:
    for i in range(j, T+1):
        minus[i] += minus[i-j]
plus = minus.copy()
for d in range(5*m+1, 6*m+1):
    for i in range(T, d-1, -1):
        minus[i] -= minus[i-d]
        plus[i] += plus[i-d]

for lam, h, t, _ in points:
    C, S = minus[t], plus[t]
    assert (S+C)%2 == 0
    E, O = (S+C)//2, (S-C)//2
    assert E > 0 and O >= 0 and E-O == C
    print(f"lambda={lam} h={h} t={t} coefficient={C}")
    if C:
        d = 0
        while 10**d * abs(C) < 100000 * E:
            d += 1
        print(f"  floor(10^{d} * abs(coefficient)/even)={10**d*abs(C)//E}")
    else:
        print("  odd = even exactly")
```
