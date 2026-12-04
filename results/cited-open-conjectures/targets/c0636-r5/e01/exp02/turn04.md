```python
from math import isqrt

def test(h):
    lam = 8
    m = 5
    while h * (h - 1)**(5*m) > lam * h**(5*m):
        m += 5
    J = [*range(1, m + 1), 2*m - 1, 3*m - 1]
    Q = 1 << 128

    # Outward rational bounds for Q*U(z), Q*V, and the saddle degree.
    ulo = uhi = Q
    vlo = tlo = 0
    for j in J:
        p, r = (h - 1)**j, h**j
        d = r - p
        ulo = ulo*r // d
        uhi = (uhi*r + d - 1) // d
        vlo += Q*j*j*p*r // (d*d)
        tlo += Q*j*p // d
    vhi = vlo + len(J)
    t = tlo // Q
    assert tlo + len(J) <= (t + 1)*Q
    assert 2 <= t <= (5*m*m - 5*m + 4)//2

    minus = [1, -2, 1] + [0]*(t - 2)
    for j in J:
        for i in range(j, t + 1):
            minus[i] += minus[i-j]
    plus = minus.copy()
    for d in range(5*m + 1, 6*m + 1):
        for i in range(t, d - 1, -1):
            minus[i] -= minus[i-d]
            plus[i] += plus[i-d]
    C, S = minus[t], plus[t]
    assert (C + S) % 2 == 0
    E, O = (S + C)//2, (S - C)//2

    mass6 = 10**6 * (h-1)**(5*m+1) * (h**m - (h-1)**m) // h**(6*m)
    print(f"h={h} lambda={lam} n={m//5} m={m} t={t} floor(10^6*active_mass)={mass6}")
    print(f"coefficient={C}", flush=True)
    if C <= 0 or min(E, O) <= 0:
        print("even, odd:", E, O, flush=True)
        return

    # Bound Q*sqrt(2*pi*V) and Q*z^(-t), then certify floors of X/M.
    pi_num, pi_den = 3141592653589793, 10**15
    rootlo = isqrt(2*pi_num*vlo*Q // pi_den)
    roothi = isqrt(2*(pi_num+1)*vhi*Q // pi_den) + 1
    zlo = Q * h**t // (h-1)**t
    def normalized(x, scale):
        v = scale*x*h*h*Q
        return (v*rootlo // ((zlo+1)*uhi), v*roothi // (zlo*ulo))

    print("bounds for floor(10^6*even/M), floor(10^6*odd/M), floor(10^9*C/M):",
          normalized(E, 10**6), normalized(O, 10**6), normalized(C, 10**9))
    print("floor(10^12*C/even):", 10**12*C//E, flush=True)

for h in (80, 320, 640):
    test(h)
```
