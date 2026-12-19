```python
def parameters(h):
    # h*z^(5m) <= 8, compared by cross multiplication.
    m = 5
    while h * (h - 1)**(5*m) > 8 * h**(5*m):
        m += 5
    J = [*range(1, m + 1), 2*m - 1, 3*m - 1]
    terms = []
    for j in J:
        p = (h - 1)**j
        terms.append((j*p, h**j - p))

    # Certify the floor without constructing a huge common denominator.
    scale = 1 << 32
    while True:
        lower = sum(scale*u // v for u, v in terms)
        t = lower // scale
        if lower + len(J) <= (t + 1)*scale:
            return m, J, t
        scale <<= 32

def experiment(h):
    m, J, t = parameters(h)
    D = 5*m*m - 5*m + 4
    assert 2 <= t <= D - 2
    base = [1, -2, 1] + [0]*(t - 2)
    for j in J:
        for i in range(j, t + 1):
            base[i] += base[i-j]

    plus, minus = base, base.copy()
    for d in range(5*m + 1, 6*m + 1):
        for i in range(t, d - 1, -1):
            plus[i] += plus[i-d]
            minus[i] -= minus[i-d]

    S, C = plus[t], minus[t]
    assert (S - C) % 2 == 0
    E, O = (S + C)//2, (S - C)//2
    print(f"h={h} m={m} n={m//5} t={t}", flush=True)
    print(f"  even={E}\n  odd={O}\n  coefficient={C}", flush=True)
    if E > 0:
        print(f"  floor(10^12 * coefficient/even)={10**12*C//E}", flush=True)

for h in (80, 160, 320, 390, 512):
    experiment(h)
```
