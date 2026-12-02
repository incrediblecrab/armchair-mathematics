```python
from fractions import Fraction
from math import comb, factorial, prod

def multiply(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, v in enumerate(p):
        for j, w in enumerate(q):
            out[i + j] += v * w
    return out

def evaluate(p, x):
    v = 0
    for c in reversed(p):
        v = v * x + c
    return v

def cutoff(N, c):
    return tuple(k for i in range(1, N + 1)
                 if (k := min(N, c - i) - i + 1) > 0)

def test(N, h, s):
    a = N + 1 - h // 2 - s
    b = a + h - 1
    lam, mu = cutoff(N, b), cutoff(N, a - 1)
    cells = [(i, j) for i in range(1, N + 1) for j in range(i, N + 1)
             if a <= i + j <= b]
    m = len(cells)
    assert m == sum(lam) - sum(mu)
    bit = {c: 1 << k for k, c in enumerate(cells)}
    pred = [bit.get((i - 1, j), 0) | bit.get((i, j - 1), 0) for i, j in cells]
    assert all(bool(p) == (i + j > a) for (i, j), p in zip(cells, pred))
    assert all(((i + 1, j) in bit or (i, j + 1) in bit) == (i + j < b)
               for i, j in cells)

    ideals = [0]
    for k, p in enumerate(pred):
        ideals += [v | (1 << k) for v in ideals if v & p == p]
    index = {v: i for i, v in enumerate(ideals)}
    assert ideals[-1] == (1 << m) - 1 and len(ideals) <= 2**N
    sweeps = []
    for k, p in enumerate(pred):
        u = 1 << k
        sweeps.append([(i, index[v | u]) for i, v in enumerate(ideals)
                       if not v & u and v & p == p])

    # Each J contained in K reaches K exactly once per sweep:
    # add the cells of K minus J in their fixed row-major order.
    dp = [1] + [0] * (len(ideals) - 1)
    counts = [0]
    for t in range(1, m + 2):
        for edges in sweeps:
            for i, j in edges:
                dp[j] += dp[i]
        counts.append(dp[-1])
    assert counts[1:3] == [1, len(ideals)]

    r, e = divmod(m - h, 2)
    xs = [t * (t + h - 1) for t in range(1, r + 2)]
    dd = [Fraction(counts[t], prod(range(t, t + h)) * (2*t + h - 1)**e)
          for t in range(1, r + 2)]
    for k in range(1, r + 1):
        for j in range(r, k - 1, -1):
            dd[j] = (dd[j] - dd[j - 1]) / (xs[j] - xs[j - k])

    poly = [dd[-1]]
    for j in range(r - 1, -1, -1):
        poly = multiply(poly, [-xs[j], h - 1, 1])
        poly[0] += dd[j]
    q0 = poly[0]
    if e:
        poly = multiply(poly, [h - 1, 2])
    for j in range(h):
        poly = multiply(poly, [j, 1])
    assert len(poly) == m + 1 and poly[-1] > 0
    assert all(evaluate(poly, t) == n for t, n in enumerate(counts))
    assert poly[1] == factorial(h - 1) * (h - 1)**e * q0

    # Recover the descent vector directly from the integer counts,
    # without using the reciprocity interpolation.
    A = [sum((-1)**j * comb(m + 1, j) * counts[d + 1 - j]
             for j in range(d + 1)) for d in range(m + 1)]
    assert not any(A[m - h + 1:])
    A = A[:m - h + 1]
    assert A == A[::-1] and min(A) >= 0
    assert poly[1] == sum(Fraction((-1)**d * v, m * comb(m - 1, d))
                          for d, v in enumerate(A))
    bad = [(k, str(v)) for k, v in enumerate(poly) if v < 0]
    if bad:
        print("COUNTEREXAMPLE", (N, h, s, a, b), "lambda,mu", lam, mu,
              "negative coefficients", bad, "Omega(1..r+1)", counts[1:r+2],
              "descent vector", A, flush=True)
    return (poly[1], (N, h, s, a, b), m, e, len(ideals),
            sum(v > 0 for v in poly[1:]), len(bad), lam, mu)

rows = []
for N in range(12, 16):
    for h in range(4, 8):
        for s in (0, 1):
            row = test(N, h, s)
            rows.append(row)
            lin, _, m, e, ideals, pos, neg, _, _ = row
            print(f"N={N} h={h} s={s} m={m} e={e} ideals={ideals} "
                  f"[t]={lin} positive={pos}/{m} negative={neg}", flush=True)

print("TOTAL bands, positive-degree coefficients, positive, negative:",
      len(rows), sum(v[2] for v in rows), sum(v[5] for v in rows),
      sum(v[6] for v in rows))
for label, lin in (("MIN", min(v[0] for v in rows)), ("MAX", max(v[0] for v in rows))):
    for v in rows:
        if v[0] == lin:
            print(label, "[t] =", str(lin), "(N,h,s,a,b) =", v[1],
                  "lambda =", v[7], "mu =", v[8])
```
