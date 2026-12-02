```python
from math import comb, factorial
from fractions import Fraction

ts = (12, 16, 20)
sizes = sorted({s for t in ts for s in (t*t - 1, t*t)})
N = max(sizes)

def exact_div(x, y):
    q, rem = divmod(x, y)
    assert rem == 0
    return q

# Tabulate the six short rows by Bornemann (35), not by stable extrapolation.
# v[j] = (j!)^2 [z^j] v_l(4z); C[j] counts LIS <= l.
fac = [factorial(q) for q in range(N + 1)]
B = [[comb(q, j)**2 for j in range(q + 1)] for q in range(N + 1)]
W = [[(6*j*(q-j) - 2*q) * (1 if 2*j == q else 2) * B[q][j]
      for j in range(q//2 + 1)] for q in range(N + 1)]
short = {s: [0]*(s + 1) for s in sizes}
prev = dict.fromkeys(sizes, 0)
for l in range(1, N + 1):
    a = l + 1
    v = [0]*(N + 1)
    C = fac.copy()
    for q in range(a, N + 1):
        if q == a:
            v[q] = q
        else:
            w = W[q]
            nonlinear = sum(w[j]*v[j]*v[q-j] for j in range(a, q//2 + 1))
            v[q] = exact_div(nonlinear - (4*q-6)*q*q*v[q-1],
                             q*((q-1)**2 - l*l))
        b = B[q]
        C[q] = exact_div(q*q*C[q-1] - sum(b[j]*v[j]*C[q-j]
                                            for j in range(a, q+1)), q)
    for s in sizes:
        if l <= s:
            short[s][s-l] = C[s] - prev[s]
            prev[s] = C[s]

for s, row in short.items():
    assert sum(row) == fac[s] and min(row[:s]) > 0
    assert row[:2] == [1, (s-1)**2]
    assert row[s-2:s] == [comb(2*s, s)//(s+1) - 1, 1]

def stable(s, r):
    assert s >= 2*r - 1
    row = [0]*(r+1)
    marked = 1
    for j in range(r+1):
        term = marked
        for k in range(j, r+1):
            row[k] += term
            term = -term*(2*s-1-j-k)//(k-j+1)
        marked = marked*(s-j)**2//(j+1)
    return row

def dot(short_row, long_row):
    return sum(x*y for x, y in zip(short_row, reversed(long_row)))

def sign(x):
    return (x > 0) - (x < 0)

raw = []
for t in ts:
    m = r = t*t
    center = (m-1)*t + r-1
    lo, hi = center-2*t, center+2*t
    ns = range(lo, hi+1)
    L = {s: stable(s, r) for s in (lo, lo+1)}
    # Three-term rook recurrence for F_s, truncated at z^r.
    for s in range(lo+2, hi+2):
        u, v = L[s-1], L[s-2]
        c, b = 2*s-3, (s-1)**2
        L[s] = [u[0], u[1]+c*u[0]] + [
            u[k]+c*u[k-1]+u[k-2]-b*v[k-2] for k in range(2, r+1)]
    assert L[hi+1] == stable(hi+1, r)

    gaps, signs, parts = {}, {}, {}
    for n in ns:
        u, v = L[n], L[n+1]
        w0, w1 = u[r], (m-1)**2*u[r-1]
        signs[n] = sign(w0-w1)
        gaps[n] = Fraction(abs(w0-w1), w0+w1)
        A = dot(short[m], u)
        D = dot(short[m-1], v) - A
        S01 = v[r] + (m-2)**2*v[r-1] - w0 - w1
        parts[n] = S01, D-S01, D, A

    crossings = [(n,n+1) for n in range(lo,hi) if signs[n] != signs[n+1]]
    bestgap = min(gaps.values())
    closest = [n for n in ns if gaps[n] == bestgap]
    selected = sorted(set(closest).union(n for pair in crossings for n in pair))
    print("t, m=r, n*, window:", t, m, center, (lo,hi))
    print("crossings, closest, endpoint signs:", crossings, closest, (signs[lo],signs[hi]))
    print("D counts (negative, zero, positive) over whole window:",
          tuple(sum(sign(parts[n][2]) == i for n in ns) for i in (-1,0,1)))
    for n in selected:
        S01, R, D, A = parts[n]
        print("n=d, sign(w0-w1), floor(10^12 relative gap), "
              "floor(10^9 (S01,R,D)/A):", n, signs[n], 10**12*gaps[n]//1,
              tuple(10**9*x//A for x in (S01,R,D)), flush=True)
        raw.append((m,n,S01,R))
    for n in ns:
        if parts[n][2] < 0 and n not in selected:
            raw.append((m,n,*parts[n][:2]))

for m,n,S01,R in raw:
    print(f"m=r={m} n=d={n}\nsubtotal(h=0,1)={S01:+d}\nremainder(h>=2)={R:+d}")
    if S01+R < 0:
        print("COUNTEREXAMPLE D =", S01+R)
```
