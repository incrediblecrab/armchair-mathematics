```python
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import accumulate, permutations, product
from math import comb

mu = (6, 4, 3, 1)
targets = ((4, 3, 3, 2, 2), (4, 4, 2, 2, 2))
n = sum(mu)
def hooks(shape):
    for i, row in enumerate(shape):
        for j in range(1, row + 1):
            yield row - j, sum(s >= j for s in shape[i+1:])

A = sum(a for a, l in hooks(mu))
B = sum(l + 1 for a, l in hooks(mu))
base = A + 1
L = A + base * B + 1
assert (A, B, L) == (24, 27, 700)
zero = (0,) * L
one = (1,) + zero[1:]

# Exact arithmetic in Z[q]/q^700; factors store powers of (1-q^h).
def apply_factors(poly, factors):
    v = list(poly)
    for h, e in factors:
        assert h > 0
        for _ in range(max(e, 0)):
            for d in range(L-1, h-1, -1):
                v[d] -= v[d-h]
        for _ in range(max(-e, 0)):
            for d in range(h, L):
                v[d] += v[d-h]
    return v

@cache
def strips(outer, size):
    ranges = [range(lo, hi+1) for lo, hi in zip(outer[1:] + (0,), outer)]
    return tuple(tuple(s for s in v if s)
                 for v in product(*ranges) if sum(outer)-sum(v) == size)

@cache
def psi(outer, inner):
    # Macdonald P branching: b_inner(c)/b_outer(c) on R minus C.
    pad = inner + (0,) * (len(outer)-len(inner))
    cols = {j for u, v in zip(outer, pad) for j in range(v+1, u+1)}
    factors = Counter()
    for i, (u, v) in enumerate(zip(outer, pad)):
        if u == v:
            continue
        for j in range(1, v+1):
            if j in cols:
                continue
            for shape, sign in ((inner, 1), (outer, -1)):
                a = shape[i] - j
                l = sum(s >= j for s in shape[i+1:])
                factors[a + base*(l+1)] += sign
                factors[a+1 + base*l] -= sign
    return tuple((h, e) for h, e in sorted(factors.items()) if e)

@cache
def monomial(shape, content):
    assert sum(shape) == sum(content)
    if not content:
        return one
    if len(shape) > len(content) or any(
        sum(content[:i]) > sum(shape[:i]) for i in range(1, len(content)+1)
    ):
        return zero
    if len(content) == 1:
        return one
    out = [0] * L
    for inner in strips(shape, content[-1]):
        p = monomial(inner, content[:-1])
        if p is not zero:
            term = apply_factors(p, psi(shape, inner))
            out = [a+b for a, b in zip(out, term)]
    return tuple(out)

def numerator(lam):
    # Extract x^(lambda+delta) after multiplying P_mu by the alternant.
    m = len(lam)
    weights = Counter()
    for perm in permutations(range(m)):
        gamma = tuple(lam[i] + perm[i] - i for i in range(m))
        if min(gamma) < 0 or max(gamma) > mu[0]:
            continue
        inv = sum(u > v for i, u in enumerate(perm) for v in perm[i+1:])
        weights[tuple(sorted(filter(None, gamma), reverse=True))] += (-1)**inv
    p = [0] * L
    for gamma, w in weights.items():
        if w:
            p = [a+w*b for a, b in zip(p, monomial(mu, gamma))]
    cell = Counter(a + base*(l+1) for a, l in hooks(mu))
    b = apply_factors(p, cell.items())
    assert b == b[::-1]
    return b

def specialize(entries, k):
    v = [0] * (A+k*B+1)
    for i, j, b in entries:
        v[i+k*j] += b
    for _ in range(n):
        v = list(accumulate(v))
    assert v[-n:] == [0]*n
    v = v[:-n]
    assert v == v[::-1]
    return v

def at(v, d):
    return v[d] if 0 <= d < len(v) else 0

def diff2(grid, a, b):
    return sum((-1)**(a+b-u-v)*comb(a,u)*comb(b,v)*grid[u,v]
               for u in range(a+1) for v in range(b+1))

for lam, expected_nnz, expected_center in zip(
    targets, (440, 412),
    (103033944020218871894007214, 53343335367017918642473306)
):
    b = numerator(lam)
    entries = [(e % base, e // base, z) for e, z in enumerate(b) if z]
    assert len(entries) == expected_nnz
    f = {k: specialize(entries, k) for k in range(1, 65)}
    assert f[49][637] == expected_center
    print("TARGET", lam, "numerator nnz", len(entries), "range", (min(b), max(b)),
          "sha256(comma-joined b in increasing i+25j)",
          sha256(",".join(map(str,b)).encode()).hexdigest())

    small = [c for k in range(1,49) for c in f[k]]
    bad = next(((k,d,c) for k in range(1,49) for d,c in enumerate(f[k]) if c<0), None)
    print("k=1..48: tested, zero, positive, negative, min-positive, first negative:",
          len(small), small.count(0), sum(c>0 for c in small), sum(c<0 for c in small),
          min(c for c in small if c>0), bad)
    print("identically zero k:", [k for k in range(1,49) if not any(f[k])])

    window = Counter()
    for r in range(B+1):
        for u in range(-24,25):
            row = [at(f[k], r*k+u) for k in range(49,64)]
            coeffs = []
            while len(row)>1:
                coeffs.append(row[0])
                row = [y-x for x,y in zip(row,row[1:])]
            assert row == [0]
            window["zero" if not any(coeffs) else "pass" if min(coeffs)>=0 else "fail"] += 1
    print("window polynomial counts:", dict(window))

    differences = []
    neg_layers = []
    layer_counts = []
    for r in range(B):
        grid = {}
        for x in range(15):
            for y in range(15-x):
                k = 50+x+y
                grid[x,y] = f[k][r*k+25+x]
        assert all(diff2(grid,a,14-a)==0 for a in range(15))
        co = {(a,b):diff2(grid,a,b) for a in range(14) for b in range(14-a)}
        vals = list(co.values())
        differences += vals
        layer_counts.append((sum(c>0 for c in vals),sum(c<0 for c in vals)))
        if min(vals)<0:
            neg_layers.append((r, min(vals), min(co,key=co.get)))
    print("gap (positive,negative) difference counts, r=0..26:", layer_counts)
    print("gap differences total, zero, min, min-positive, max:",
          len(differences), differences.count(0), min(differences),
          min(c for c in differences if c>0), max(differences))
    print("k=50 gap centers at r=0,6,13:", [f[50][50*r+25] for r in (0,6,13)])
    if neg_layers:
        print("layers with negative differences:", neg_layers)
        candidate = None
        for k in range(50,201):
            v = f[k] if k in f else specialize(entries,k)
            for r, _, _ in neg_layers:
                for x in range(k-49):
                    d = r*k+25+x
                    if v[d]<0:
                        candidate = (mu,lam,k,d,v[d])
                        break
                if candidate:
                    break
            if candidate:
                break
        print("negative integer evaluation through k=200:", candidate)
```
