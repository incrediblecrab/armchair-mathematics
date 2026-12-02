```python
from math import comb

def D(L, a):
    b = [0] * (len(a) + 1)
    for j, c in enumerate(a):
        b[j] += (j + 1) * c
        b[j + 1] += (L - j) * c
    return b

# Sum (9) over deletion sets, factoring out the final pair insertion.
rows = {}
prev = [[1, 1], [1]]
for k in range(2, 65):
    curr = []
    for i in range(k + 1):
        L = 3 * (k - 1) - i
        inner = D(L, prev[i]) if i < k else [0] * len(prev[i - 1])
        if i:
            assert len(inner) == len(prev[i - 1])
            inner = [a + b for a, b in zip(inner, prev[i - 1])]
        P = D(L + 1, inner)
        assert len(P) - 1 == 2*k - i - 1 and P[-1] > 0 and P[0] == comb(k, i)
        curr.append(P)
        if k >= 16 and abs(i - k//2) <= 1:
            rows[k, i] = P
    prev = curr

# Independently recover every scanned coefficient from JS and the generating function.
samples = {key: [0] for key in rows}
diag = [[1]] + [[0] * (k + 1) for k in range(1, 65)]
for n in range(1, 1 + max(map(len, rows.values()))):
    for k in range(1, 65):
        for i, c in enumerate(diag[k - 1]):
            diag[k][i] += n*n*c
            diag[k][i + 1] += n*c
    for (k, i), P in rows.items():
        if n <= len(P):
            samples[k, i].append(diag[k][i])
for (k, i), P in rows.items():
    s = samples[k, i]
    w = [(-1)**b * comb(3*k - i + 1, b) for b in range(len(P) + 1)]
    assert P == [sum(w[b] * s[n-b] for b in range(n + 1))
                 for n in range(1, len(P) + 1)], (k, i)

counts = [[0, 0, 0], [0, 0, 0]]  # negative, zero, positive
witness = [None, None]
closest = {}
stationary = 0
for (k, i), P in rows.items():
    d = len(P) - 1
    # F(t) = 32^d P(t/32), so F^(j)(-m) is exactly U_j.
    descending = [P[j] << (5*(d-j)) for j in range(d, -1, -1)]
    for m in range(4, 257):
        u, v, h = descending[0], 0, 0
        for c in descending[1:]:
            u, v, h = c - m*u, u - m*v, 2*v - m*h
        vv = v*v
        lag = vv - u*h
        sharp = d*lag - vv
        for j, value in enumerate((lag, sharp)):
            counts[j][1 + (value > 0) - (value < 0)] += 1
            if value < 0 and witness[j] is None:
                witness[j] = (k, i, m, value)
        if vv:
            # Compare d*L/P'^2 exactly; 1 is the sharpened threshold.
            num = d*lag
            for key in (k, "all"):
                old = closest.get(key)
                if old is None or num*old[1] < old[0]*vv:
                    closest[key] = (num, vv, (k, i, m))
        else:
            stationary += 1

assert len(rows) == 147 and all(sum(c) == 147*253 for c in counts)
print("independently matched rows:", len(rows))
for label, count, hit in zip(("Laguerre", "sharpened"), counts, witness):
    print(label, "(negative, zero, positive):", tuple(count), "first witness:", hit)
print("grid evaluations with P'=0:", stationary)
for key in (16, 32, 48, 64, "all"):
    num, den, where = closest[key]
    print(key, "minimum d*L/P'^2 at", where, "floor(10^6 * ratio) =", 10**6*num//den)
```
