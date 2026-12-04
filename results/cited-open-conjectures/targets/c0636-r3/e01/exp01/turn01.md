```python
from itertools import chain

N = 1024
limit = 50*N + 2
base = [1] + [0]*limit
old_m = 1
rows = {}
worst = minimum = None
negative = []
zeros = checked = endpoint_maxima = 0
samples = {1, 60, 61, 64, 128, 256, 512, 1024}

for n in range(1, N+1):
    m = 5*n
    a, b = 2*m-1, 3*m-1
    T = 10*m+2
    # Retain the coin-change table for parts 2,...,m across successive n.
    for d in range(old_m+1, m+1):
        for i in range(d, limit+1):
            base[i] += base[i-d]
    old_m = m
    H = base[:T+1]
    for d in (a, b):
        for i in range(d, T+1):
            H[i] += H[i-d]

    if n in (1, 61):
        # Independent check: expand the actual box numerator, without telescoping.
        direct = [H[0]] + [H[i]-H[i-1] for i in range(1, T+1)]
        for d in range(5*m+1, 6*m+1):
            for i in range(T, d-1, -1):
                direct[i] -= direct[i-d]

    best = None
    local_min = None
    for t in range(5*m, T+1):
        u = t-5*m-1
        E = H[t]-H[t-1]
        J = (H[u] if u >= 0 else 0) - (H[u-m] if u >= m else 0)
        C = E-J
        if n in (1, 61):
            assert direct[t] == C, (n,t,direct[t],C)
        checked += 1
        if C < 0:
            negative.append((n,t,E,J,C))
        zeros += C == 0
        if local_min is None or C < local_min[0]:
            local_min = (C,t)
        if E > 0 and (best is None or J*best[1] > best[0]*E):
            best = (J,E,t)
        if n == 61 and t in (5*m+1, 6*m+2, 10*m, T-1, T):
            print("certificate (n,t,E,J,E-J):", n,t,E,J,C)
    if n >= 61:
        if minimum is None or local_min[0] < minimum[0]:
            minimum = (*local_min,n)
        if best and (worst is None or best[0]*worst[1] > worst[0]*best[1]):
            worst = (*best,n)
        endpoint_maxima += bool(best and best[2] == T)
    if n in samples and best and best[0] > 0:
        J,E,t = best
        p = len(str(E))-len(str(J))
        if E < J*10**p:
            p -= 1
        rows[n] = (local_min[1],t,p)  # 10^p <= E/J < 10^(p+1) at maximum J/E

print("tested n=1..", N, "and every 5m <= t <= 10m+2")
print("counts (checked,zero,negative):", checked,zeros,len(negative))
print("first negative certificates:", negative[:10])
print("n>=61 minimum (coefficient,t,n):", minimum)
print("n>=61 maximum J/E (J,E,t,n):", worst)
print("n>=61 maximum J/E first attained at 10m+2:", endpoint_maxima, "of", N-60)
print("sample n: (argmin coefficient, argmax J/E, floor(log10(E/J)) there):", rows)
```
