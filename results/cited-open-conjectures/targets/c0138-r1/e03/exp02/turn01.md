```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import gcd, isqrt

buckets = defaultdict(list)
for n in range(2, 81):
    for v in range(1, n*n):
        k = n**4 - v*v
        if k > 5000 and isqrt(k)**2 != k:
            buckets[k].append((n, v))

keys = sorted(k for k, seeds in buckets.items() if len(seeds) >= 2)
scan = keys[:300]
print("qualifying k:", len(keys), "scanned:", len(scan), "endpoints:", (scan[0], scan[-1]))

def seed(n, v):
    X = F(2*(n*n + v))
    return X, 2*n*X

def add(A, B, k):
    if A is None:
        return B
    if B is None:
        return A
    X, Y = A
    U, V = B
    if X == U:
        if Y == -V:
            return None
        assert Y == V
        slope = (3*X*X + 4*k)/(2*Y)
    else:
        slope = (V-Y)/(U-X)
    W = slope*slope-X-U
    return W, slope*(X-W)-Y

def multiples(A, k):
    out = {0: None}
    for i in range(1, 5):
        C = add(out[i-1], A, k)
        out[i] = C
        out[-i] = None if C is None else (C[0], -C[1])
    return out

counts = Counter()
best = {}
curve_counts = Counter()

def record(label, score, row):
    if label not in best or score > best[label][0]:
        best[label] = score, row

for k in scan:
    seeds = buckets[k][:2]
    A, B = (multiples(seed(*s), k) for s in seeds)
    reps = defaultdict(dict)
    # Simultaneous negation preserves |Y/(2X)|; these are all 40 sign pairs.
    for i in range(5):
        for j in (range(1, 5) if i == 0 else range(-4, 5)):
            C = add(A[i], B[j], k)
            counts["coefficient pairs modulo sign"] += 1
            if C is None or C[0] == 0:
                continue
            X, Y = C
            x = Y/(2*X)
            p, q = abs(x.numerator), x.denominator
            if q == 1:
                continue
            z = (X/2 - x*x)*q*q
            assert z.denominator == 1 and z.numerator**2 == p**4-k*q**4
            kind = "mixed" if i*j else "pure"
            reps[p, q].setdefault(kind, (i, j))
    found = set()
    for (p, q), coeffs in reps.items():
        counts["distinct (k,p,q) with q>1"] += 1
        if gcd(p, k) != 1:
            continue
        counts["coprime"] += 1
        M = k*q**4
        d = p**4-M
        P = d*p*k*q
        R = F(M*M, P**3)
        assert d > 0 and R == F(q**5, k*(d*p)**3)

        # The root is below p/q. Its exact CF cylinder on this side
        # ends at the mediant with the lower Farey parent a/b.
        b = pow(p, -1, q)
        a = (p*b-1)//q
        L, D = p+a, q+b
        conv = L**4 < k*D**4
        row = dict(k=k, seeds=seeds, coeffs=coeffs, p=p, q=q,
                   z=isqrt(d), d=d, M=M, c=p**4, P=P, R=R,
                   lower_mediant=(L, D), convergent=conv)
        if "mixed" in coeffs:
            counts["coprime mixed"] += 1
            record("mixed before convergence filter", R, row)
        if not conv:
            continue
        for label in ("all", *coeffs):
            counts["eligible "+label] += 1
            found.add(label)
            record("eligible "+label, R, row)
        counts["R > 32/135"] += R > F(32, 135)
        counts["R > 1"] += R > 1
        counts["c^2 > P^3"] += p**8 > P**3
    curve_counts.update(found)

print("counts:", dict(counts))
print("curves with eligible points:", dict(curve_counts))
for label, (score, row) in best.items():
    print(label, ":", row)
```
