```python
from math import comb, factorial

A = {1: {1: 1, 2: 0}}
for s in range(1, 154):
    old = A[s]
    row = {s + 1: 1, s + 2: 0}
    for k in range(s, (s + 1) // 2 - 1, -1):
        z = (s + 1)**2 * (old[k] + old[k + 1]) - (s + k + 1) * row[k + 1]
        row[k], rem = divmod(z, s - k + 1)
        assert 2*k >= s and rem == 0 and row[k] > 0
    A[s + 1] = row
print("Recurrence (2) reached row 154; P[18,9] =", A[18][9], flush=True)

def parts(n, cap):
    if n == 0:
        yield ()
    for w in range(min(n, cap), 0, -1):
        for tail in parts(n - w, w):
            yield (w,) + tail

P = {}
for s in range(17, 37):
    row = [0] * (s + 1)
    fact = factorial(s)
    for lam in parts(s, s):
        below = [0] * lam[0]
        hooks = 1
        for w in reversed(lam):
            for j in range(w):
                hooks *= w - j + below[j]
                below[j] += 1
        f, rem = divmod(fact, hooks)
        assert rem == 0
        row[lam[0]] += f*f
    assert sum(row) == fact
    assert all(row[k] == v for k, v in A[s].items() if k <= s)
    P[s] = row
print("Short hook-length rows 17..36 agree with sector overlap.", flush=True)

def coeff(q, s, d):
    return sum(P[q][i] * A[s][d-i]
               for i in range(max(1, d-s), min(q, d-1) + 1))

def sides(m, n, h):
    return coeff(m-1, n+1, n+h), coeff(m, n, n+h)

best = None
fail = []
for h in range(-2, 3):
    pos = zero = neg = 0
    best_h = None
    for m in range(18, 37):
        r = m-h
        base = 2*r
        pairs = [sides(m, n, h) for n in range(base, 4*r+2)]
        L, R = pairs[0]
        rec = (L-R, m, base, base+h, L, R)
        if best_h is None or rec < best_h:
            best_h = rec
        values = [l-u for l, u in pairs[:-1]]
        c = []
        while values:
            c.append(values[0])
            values = [b-a for a, b in zip(values, values[1:])]
        assert c[-1] == 0 and c[-2] == factorial(2*r)//factorial(r)
        l, u = pairs[-1]
        assert sum(v * comb(2*r+1, k) for k, v in enumerate(c)) == l-u
        pos += sum(v > 0 for v in c)
        zero += c.count(0)
        neg += sum(v < 0 for v in c)
        if min(c) < 0 or c[0] == 0:
            fail.append((m, h, [k for k, v in enumerate(c) if v <= 0]))
            for t, (l, u) in enumerate(pairs):
                if l < u:
                    print("WITNESS m,n,d,L,R:", m, base+t, base+t+h, l, u, flush=True)
                    break
    if best is None or best_h < best:
        best = best_h
    print("h, Newton (+,0,-), minimum (D,m,n,d):",
          h, (pos, zero, neg), best_h[:4], flush=True)
print("Global minimum at bases (D,m,n,d,L,R):", best)
print("Rays not certified strictly positive:", fail)
```
