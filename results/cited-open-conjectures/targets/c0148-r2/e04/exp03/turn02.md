```python
from collections import Counter
from functools import cache
from itertools import count
from math import factorial

mu = (3,)*4 + (2,)*3 + (1,)*3
v = (10, 7, 4)
n = sum(mu)
S = sum(i*r for i, r in enumerate(mu, 1))
A = sum(r*(r-1)//2 for r in mu)

@cache
def triples(s):
    return sorted((s-b-c, b, c) for b in range(s+1) for c in range(b+1)
                  if s-b-c >= b)

parts = triples(n)
vi = parts.index(v)

def strip(old, new):
    # A vertical strip in the original diagrams interlaces their column heights.
    return new[0] >= old[0] >= new[1] >= old[1] >= new[2] >= old[2]

@cache
def factors(old, new, h):
    # psi' = product over changed columns outside changed rows of b_new/b_old.
    out = Counter()
    for j in range(3):
        if new[j] == old[j]:
            continue
        for i in range(old[j]):
            row = sum(x > i for x in old)
            if row != sum(x > i for x in new):
                continue
            arm = row-1-j
            l0, l1 = old[j]-1-i, new[j]-1-i
            out[arm-h*(l1+1)] += 1
            out[arm+1-h*l1] -= 1
            out[arm-h*(l0+1)] -= 1
            out[arm+1-h*l0] += 1
    return out

def kostka(r, a):
    x, y, z = a
    return max(0, min(r[0], x+y-r[2]) - max(r[1], x+y-r[1], x, y) + 1)

K = [[kostka(r, a) for a in parts] for r in parts]
cells = [(w-1-j, sum(y > j for y in mu[i+1:]))
         for i, w in enumerate(mu) for j in range(w)]

# Recover the numerator before dividing by (q-1)^21. From (2.5), its
# degrees lie in [0,h*S+A]; its Schur coefficients in each degree have
# magnitude at most 21! * 42^21 (21-variable Vandermonde extraction).
p = 2**224 - 2**96 + 1  # NIST P-224 prime
bound = factorial(n)*(2*n)**n
assert 2*bound < p and 5*S+A < 512
for base in count(2):
    root = pow(base, (p-1)//1024, p)
    if pow(root, 512, p) == p-1:
        break
roots = [pow(root, i, p) for i in range(1024)]
one_minus = [(1-x) % p for x in roots]
inv_one_minus = [0] + [pow(x, -1, p) for x in one_minus[1:]]
inv512 = pow(512, -1, p)

for h in (4, 5):
    products, codes, plans = {}, {}, []
    for i, alpha in enumerate(parts):
        a, b, c = alpha
        first = (a, 0, 0)
        row = {}
        for mid in triples(a+b):
            if not strip(first, mid):
                continue
            for j, end in enumerate(parts):
                if not strip(mid, end):
                    continue
                assert j >= i
                fac = factors(first, mid, h).copy()
                fac.update(factors(mid, end, h))
                key = []
                for e, mult in sorted(fac.items()):
                    if mult:
                        assert 0 < abs(e) < 1024
                        code = codes.setdefault((e, mult < 0), len(codes))
                        key.extend([code]*abs(mult))
                key = tuple(key)
                row.setdefault(j, []).append(products.setdefault(key, len(products)))
        assert row[i] == [products[()]]
        plans.append(row)

    vals = [[] for _ in parts]
    for odd in range(1, 1024, 2):
        facval = [(inv_one_minus if inv else one_minus)[(odd*e) % 1024]
                  for e, inv in codes]
        weights = []
        for key in products:
            z = 1
            for i in key:
                z = z*facval[i] % p
            weights.append(z)
        # One inverse row solves all Schur right-hand sides: w M = unit_v.
        w = [0]*len(parts)
        w[vi] = 1
        for i, row in enumerate(plans):
            if w[i]:
                for j, paths in row.items():
                    if j != i:
                        w[j] = (w[j] - w[i]*sum(weights[k] for k in paths)) % p
        scale = roots[(odd*A) % 1024]
        for arm, leg in cells:
            scale = scale*(roots[(odd*(h*(leg+1)-arm)) % 1024]-1) % p
        for dest, ks in zip(vals, K):
            dest.append(scale*sum(u*k for u, k in zip(w, ks)) % p)

    polys = [[] for _ in parts]
    for d in range(512):
        kernel = [roots[(-odd*d) % 1024] for odd in range(1, 1024, 2)]
        for f, values in zip(polys, vals):
            z = sum(x*y for x, y in zip(kernel, values))*inv512 % p
            z = z if 2*z < p else z-p
            assert abs(z) <= bound and (d <= S*h+A or z == 0)
            f.append(z)

    stats = Counter()
    D = h*S + A - n
    for r, f in zip(parts, polys):
        while f and f[-1] == 0:
            f.pop()
        for _ in range(n):
            assert sum(f) == 0
            g, acc = [], 0
            for z in f[:-1]:
                acc -= z
                g.append(acc)
            f = g
        if not f:
            stats["zero"] += 1
            continue
        lo = next(i for i, z in enumerate(f) if z)
        hi = len(f)-1
        stats["nonzero"] += 1
        stats["positive_entries"] += sum(z > 0 for z in f)
        stats["negative_entries"] += sum(z < 0 for z in f)
        stats["three_column_positive_entries"] += (r[2] > 0)*sum(z > 0 for z in f)
        stats["support_and_symmetry_match"] += (
            lo == r[1]+2*r[2] and hi == D-lo and f[lo] == f[hi] == 1
            and min(f[lo:]) > 0 and f[lo:] == f[lo:][::-1])
        if min(f) < 0:
            d = next(i for i, z in enumerate(f) if z < 0)
            print("NEGATIVE", mu, h, "lambda'=", r, d, f[d])
        if r == (11, 7, 3):
            print("Pieri named:", h, (lo, hi), D//2, f[D//2], sum(f))
    print("Pieri full:", h, dict(stats))
```
