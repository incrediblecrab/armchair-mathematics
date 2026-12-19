```python
from math import gcd, isqrt
from collections import Counter
import numpy as np

W = 56
shapes = [(n, t, m) for t in range(1, W)
          for m in range(1, W - t + 1)
          for n in range(1, W + 1) if n not in (t, t + m)]
N, T, M = np.array(shapes, dtype=np.int64).T.copy()
B = M - N + 2*T
C = 4*T*(T + M - N)

# k,l are coprime after absorbing their original common factor g
# into s = g^2 D/H. The anchored slope z is unchanged.
cases = [{}, {}]
accepted = [0, 0]
def record(n, t, m, k, l, p, d):
    if d < 0:
        p, d = -p, -d
    if d <= 0 or 2*p < d:
        return
    main = p >= d
    ext = False
    if k*k*p < n*d and l*l*p < m*d:
        # The smallest g with g^2 > s is the only one we need test.
        g = isqrt(p // d) + 1
        ext = g*g*d <= 2*p and g*max(k, l) <= 10
    if not (main or ext):
        return
    u = (k*k*p - n*d)**2
    if not u:
        return
    v = 4*k*k*p*d
    h = gcd(u, v)
    key = (u//h, v//h)
    span = max(n, t+m)
    for i, ok in enumerate((main, ext)):
        if ok:
            accepted[i] += 1
            prev = cases[i].get(key, W+1)
            if span < prev:
                cases[i][key] = span

# Equal multipliers give a linear equation. This also handles equal
# root sums of arbitrarily large multiplier when the diameter is < D/2.
for n, t, m in shapes:
    record(n, t, m, 1, 1, m*m-n*n, 2*(m-n+2*t))

quadratic_pairs = square_discriminants = 0
for k in range(1, 113):
    for l in range(1, 113):
        if k == l or gcd(k, l) != 1:
            continue
        a = l*l - k*k
        # For s >= 1, |a| <= |2B| + 56^2/min(k,l)^2.
        # For the extension, max(k,l) <= 10 already implies |a| < 224.
        if (abs(a)-224)*min(k,l)**2 > W*W:
            continue
        quadratic_pairs += 1
        kl = k*l
        disc = (k*k*M - l*l*N)**2 + (kl*kl)*C
        # All intermediates are < 3*10^12 in absolute value.
        # Certify every sqrt bracket with integers, including all misses.
        pos = np.maximum(disc, 0)
        root = np.sqrt(pos).astype(np.int64)
        sq = root*root
        assert np.all(sq <= pos) and np.all(pos < sq + 2*root + 1)
        ix = np.flatnonzero(sq == disc)
        square_discriminants += len(ix)
        for j in ix.tolist():
            n, t, m = shapes[j]
            f = (m-n+2*t)*kl
            e = int(root[j])
            record(n, t, m, k, l, f+e, a*kl)
            if e:
                record(n, t, m, k, l, f-e, a*kl)

print("disjoint shapes, coprime unequal multiplier pairs, quadratic equations, square discriminants:",
      len(shapes), quadratic_pairs, len(shapes)*quadratic_pairs, square_discriminants, flush=True)
print("accepted representations and distinct anchored slopes [main, extension]:",
      accepted, [len(c) for c in cases], flush=True)

hist = [Counter(), Counter()]
best = [(-1, None), (-1, None)]
window_mask = (1 << 57)-1
for u, v in cases[0].keys() | cases[1].keys():
    spans = [c.get((u,v), W+1) for c in cases]
    lo = min(spans)-W
    step = u*v
    base = u*u
    hits = 0
    for j in range(lo, W+1):
        x = base + j*step
        if x >= 0 and isqrt(x)**2 == x:
            hits |= 1 << (j-lo)
    for start in range(lo, 1):
        score = (hits & window_mask).bit_count()
        for i, span in enumerate(spans):
            if start < span-W:
                continue
            hist[i][score] += 1
            initial = base + start*step
            witness = (step, abs(initial), initial)
            old, w = best[i]
            if score > old or (score == old and witness < w):
                best[i] = score, witness
        hits >>= 1

for i, label in enumerate(("D/H >= 1, pairs up to sign",
                           "1/2 <= D/H < 1, agreeing pairs")):
    score, (q, _, a) = best[i]
    cert = [(j, isqrt(a+j*q)) for j in range(57)
            if a+j*q >= 0 and isqrt(a+j*q)**2 == a+j*q]
    assert len(cert) == score
    print(label, "anchored windows:", sum(hist[i].values()),
          "histogram:", sorted(hist[i].items()),
          "max:", score, "(N,q,a):", (57,q,a), "index/root certificate:", cert)
bench = [j for j in range(57) if isqrt(1+24*j)**2 == 1+24*j]
print("benchmark:", len(bench), bench)
```
