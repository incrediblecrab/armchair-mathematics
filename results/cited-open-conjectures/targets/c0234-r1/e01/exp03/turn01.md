```python
from itertools import combinations, product

# F4 = F2[a]/(a^2+a+1), encoded as 0, 1, a, a+1. Addition is XOR.
F = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
one, zero = {0: 1}, {}

def add(*polys):
    r = {}
    for p in polys:
        for i, c in p.items():
            r[i] = r.get(i, 0) ^ c
    return {i: c for i, c in r.items() if c}

def mul(p, q):
    r = {}
    for i, a in p.items():
        for j, b in q.items():
            r[i+j] = r.get(i+j, 0) ^ F[a][b]
    return {i: c for i, c in r.items() if c}

def mm(A, B):
    return tuple(tuple(add(mul(A[i][0], B[0][j]), mul(A[i][1], B[1][j]))
                       for j in range(2)) for i in range(2))

def diag(d):
    return (({d: 1}, zero), (zero, {-d: 1}))

def marked(e):
    off = {0: e ^ 1} if e != 1 else zero
    return (({2: 1, 0: e}, off), (off, {-2: 1, 0: e}))

z = {1: 1, -1: 1}
S = (({1: 1}, {-1: 1}), (one, one))
for e in (1, 2, 3):
    T = ((z, {0: e}), (one, zero))
    assert mm(((z, zero), (zero, z)), mm(T, S)) == mm(S, marked(e))
    if e == 1:
        assert mm(T, S) == mm(S, diag(1))
print("Laurent-polynomial change of basis: verified for every nonzero F4 weight")

# Independent exhaustive test at s=1, using the defining cycle matchings.
n, H = 13, 2
matchings = [m for m in range(1 << n)
             if not (m & ((m << 1) | (m >> (n-1))))]
zp = [one]
for _ in range(n+H):
    zp.append(mul(zp[-1], z))
target = zp[n+H]
print("h, profiles, successes, max support, min missing target exponents, min unequal coefficients")
for h in range(H+1):
    count = hits = largest = 0
    missing = unequal = len(target)
    for exc in combinations(range(n), h):
        pad = [i for i in range(n) if i not in exc][:H-h]
        marks = sorted((*exc, *pad))
        for vals in product((2, 3), repeat=h):
            weights = dict(zip(exc, vals))
            coeff = [0] * (n//2+1)
            for m in matchings:
                c = 1
                for i, v in weights.items():
                    if (m >> i) & 1:
                        c = F[c][v]
                coeff[m.bit_count()] ^= c
            direct = add(*(mul({0: c}, zp[n+H-2*j])
                           for j, c in enumerate(coeff) if c))

            A, last = diag(0), -1
            for i in marks:
                A = mm(mm(A, diag(i-last-1)), marked(weights.get(i, 1)))
                last = i
            A = mm(A, diag(n-1-last))
            assert direct == add(A[0][0], A[1][1])
            count += 1
            hits += direct == target
            largest = max(largest, len(direct))
            missing = min(missing, len(target.keys() - direct.keys()))
            unequal = min(unequal, len(add(direct, target)))
    print(h, count, hits, largest, missing, unequal)

print("s, n, k=2n-4, H, target support, closed-path term cap, certified deficit")
for s in range(1, 7):
    H = 2*s
    n = 16**s-H-1
    d, o = 1, 0
    for _ in range(H):
        d, o = 2*d+o, d+2*o
    cap = 2*d
    target_size = 1 << (n+H).bit_count()
    assert target_size == 16**s and cap == 9**s+1 < target_size
    print(s, n, 2*n-4, H, target_size, cap, target_size-cap)
```
