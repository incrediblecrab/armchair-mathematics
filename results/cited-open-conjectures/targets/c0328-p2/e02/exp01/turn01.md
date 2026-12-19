```python
from collections import defaultdict

def gaussian(r, s, K):
    r, s = sorted((r, s))
    a = [1] + [0] * K
    for i in range(1, r + 1):
        for k in range(s + i, K + 1)[::-1]:
            a[k] -= a[k - s - i]
        for k in range(i, K + 1):
            a[k] += a[k - i]
    return a

def shapes(m):
    for r in range(m):  # exclude only (3^m)
        for j in range((3*m - 3*r)//2 + 1):
            t = 3*m - 3*r - 2*j
            blocks = [(v, n) for v, n in ((3,r), (2,j), (1,t)) if n]
            h = mass = 0
            den, num = [], []
            for i, (v, n) in enumerate(blocks):
                h += n
                mass += v*n
                drop = v - (blocks[i+1][0] if i+1 < len(blocks) else 0)
                for u in range(1, drop+1):
                    den.append(u)
                    # Numerator exponent from (23): h*(s+2) - 2*mass + u.
                    num.append((h, 2*h - 2*mass + u))
            den.remove(1)  # gain = coefficient after multiplication by 1-q
            yield 6*r + 2*j, tuple(sorted(den)), num

def other_gains(terms, s, K):
    groups = {}
    for shift, den, num in terms:
        if shift > K:
            continue
        if den not in groups:
            groups[den] = [0] * (K+1)
        offsets = [(shift, 1)]
        for h, z in num:
            e = h*s + z
            assert e > 0
            if shift + e <= K:
                offsets += [(x+e, -v) for x,v in offsets if x+e <= K]
        for x,v in offsets:
            groups[den][x] += v
    total = [0] * (K+1)
    for den, a in groups.items():
        for u in den:
            for k in range(u, K+1):
                a[k] += a[k-u]
        total = [x+y for x,y in zip(total, a)]
    return total

def p(n):
    return n//6 + int(n % 6 != 1) if n >= 0 else 0

def F(n):
    return max(0, (n+1)//2)

def certificate(m, s, k):
    big = gaussian(3*m, s, k)
    small = gaussian(3, m*s, k)
    return (big[k-1], big[k], small[k-1], small[k],
            big[k]-big[k-1]-small[k]+small[k-1])

counts = defaultdict(lambda: [0, 0, 0])  # ranks, ties, negative restricted margins
best = {}
pairs = bad_pairs = tested_full = 0
full_min_on_failure = None
negative_certificate = None
for m in range(2, 41):
    terms = list(shapes(m))
    for s in range(5, 121):
        d = m*s
        K = d + 2*m - 2
        assert K <= 3*d//2
        gains = other_gains(terms, s, K)
        pairs += 1
        full = None
        for k in range(s+1, K+1):
            R = p(k) - p(k-6*m) - F(k-d) + F(k-d-2*m)
            slack = gains[k] - R
            region = "s<k<=d" if k <= d else "d<k<d+2m-1"
            c = counts[region]
            c[0] += 1
            c[1] += slack == 0
            c[2] += slack < 0
            row = (slack, m, s, k, R, gains[k])
            if region not in best or row < best[region]:
                best[region] = row
            if slack < 0:
                if full is None:
                    full = gaussian(3*m, s, K), gaussian(3, d, K)
                    bad_pairs += 1
                A, B = full
                delta = A[k] - A[k-1] - B[k] + B[k-1]
                tested_full += 1
                assert delta >= slack
                record = (delta, m, s, k, A[k-1], A[k], B[k-1], B[k])
                if full_min_on_failure is None or record < full_min_on_failure:
                    full_min_on_failure = record
                if delta < 0 and negative_certificate is None:
                    negative_certificate = record
        if s == 5:
            # At the first drop, a largest part >=4 gives negative width,
            # so here the selected KOH summands exhaust the full Gaussian.
            A, B = gaussian(3*m, s, K), gaussian(3, d, K)
            for k in range(s+1, K+1):
                R = p(k) - p(k-6*m) - F(k-d) + F(k-d-2*m)
                assert gains[k]-R == A[k]-A[k-1]-B[k]+B[k-1]

print("oriented parameter pairs:", pairs)
for region, c in counts.items():
    print(region, "ranks/ties/restricted failures:", *c)
    slack, m, s, k, R, gain = best[region]
    print("minimum (slack,m,s,k,R,other gain):", best[region])
    print("at minimum (big[k-1],big[k],small[k-1],small[k],full gain difference):",
          certificate(m, s, k))
print("pairs with restricted failures:", bad_pairs, "ranks checked on failure:", tested_full)
print("minimum full difference on failure (delta,m,s,k,Aprev,A,Bprev,B):", full_min_on_failure)
print("counterexample to paper:", negative_certificate)
```
