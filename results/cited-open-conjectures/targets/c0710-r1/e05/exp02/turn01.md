```python
from collections import Counter
from math import gcd, isqrt

W = 56  # index span of a 57-term window

def square(x):
    return x >= 0 and isqrt(x) ** 2 == x

def rational_roots(A, B, C):
    if A == 0:
        if B:
            yield -C, B
        else:
            assert C != 0, "identically zero polynomial: infinite family"
        return
    disc = B * B - 4 * A * C
    if disc < 0:
        return
    d = isqrt(disc)
    if d * d == disc:
        yield -B + d, 2 * A
        if d:
            yield -B - d, 2 * A

pairs = [(n, k) for k in range(1, isqrt(W) + 1)
         for n in range(k*k + 1, W + 1)]
stats = Counter()
templates = {}
ratios = set()

for n1, k1 in pairs:
    x = k1*k1
    for n2, k2 in pairs:
        y = k2*k2
        # Coefficients of 4*x*y*(F2(r)^2 - F1(r)^2 - s*r).
        A = (y - x)*x*y
        C = n2*n2*x - n1*n1*y
        for s in range(1, W - n2 + 1):
            if n1 == s or n1 == s + n2:
                continue
            B = (2*(n1 - n2) - 4*s)*x*y
            stats["polynomials"] += 1
            for u, v in rational_roots(A, B, C):
                if v < 0:
                    u, v = -u, -v
                if u < v or x*u >= n1*v or y*u >= n2*v:
                    continue
                g = gcd(u, v)
                u, v = u//g, v//g
                assert A*u*u + B*u*v + C*v*v == 0
                ratios.add((u, v))
                stats["admissible rational solutions"] += 1
                span = max(n1, s + n2)
                stats["containing windows before deduplication"] += W - span + 1

                # Divide every term by the positive square F1(r)^2.
                # The anchored progression is now 1 + j*Q/P.
                P, Q = (n1*v - x*u)**2, 4*x*u*v
                g = gcd(P, Q)
                P, Q = P//g, Q//g
                key = P, Q
                # For a fixed slope, starts [span-W, 0] are nested.
                if key not in templates or span < templates[key][0]:
                    templates[key] = (span, n1, k1, n2, k2, s, u, v)

hist = Counter()
best = -1
witness = None
for (P, Q), (span, n1, k1, n2, k2, s, u, v) in templates.items():
    # Multiply by P^2: rational squareness becomes integer squareness.
    base, step = P*P, P*Q
    lo = span - W
    hits = {j for j in range(lo, W + 1) if square(base + j*step)}
    assert {0, n1, s, s+n2} <= hits
    count = sum(j in hits for j in range(lo, lo + W + 1))
    for start in range(lo, 1):
        if start != lo:
            count += (start + W in hits) - (start - 1 in hits)
        hist[count] += 1
        a = base + start*step
        if count > best or (count == best and (step, abs(a), a) < witness[0]):
            best = count
            witness = ((step, abs(a), a), start, (n1, k1, n2, k2, s, u, v))

(step, _, a), start, source = witness
certificate = [(i, isqrt(a+i*step)) for i in range(W+1) if square(a+i*step)]
benchmark = [(i, isqrt(1+24*i)) for i in range(W+1) if square(1+24*i)]
assert len(certificate) == best
print("pair types:", len(pairs), "enumeration:", dict(stats))
print("distinct r:", len(ratios), "distinct anchored slopes:", len(templates))
print("distinct (slope,start) windows:", sum(hist.values()))
print("window histogram (square count: frequency):", dict(sorted(hist.items())))
print("maximum:", best, "witness (N,q,a):", (W+1, step, a))
print("source (n1,k1,n2,k2,s,r numerator,r denominator):", source, "start:", start)
print("witness (index,root):", certificate)
print("benchmark (index,root):", benchmark)
```
