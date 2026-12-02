```python
from collections import Counter
from functools import cache
from math import comb

X = 0b111                        # y = 0
Y = sum(1 << (3*y) for y in range(3))  # x = 0
rows = 511
lines = {sum(1 << (x + 3*((s*x+b) % 3)) for x in range(3))
         for s in range(3) for b in range(3)}
lines.update(sum(1 << (b+3*y) for y in range(3)) for b in range(3))
ordinary = sorted(lines - {X, Y})
assert len(ordinary) == 10

# For a row set C, R(C) contains its identities and all columns supported
# inside C. Classify a flat by its spanned coordinate set D and its extra
# columns T. Modulo D, T must stay matchable after deleting any one row:
# |N(Q) \ D| > |Q| for every nonempty Q contained in T. This is necessary
# because a minimal tight set spans its neighborhood. It is sufficient:
# no further identity is spanned, and an omitted generic column cannot
# lie in the span unless its entire support does. Thus the restriction
# to this flat is R(D) plus |T| coloops.
union = [0]*1024
for k in range(1, 1024):
    bit = k & -k
    union[k] = union[k ^ bit] | ordinary[bit.bit_length()-1]

@cache
def strict(u, p):
    return sum(1 << d for d in range(512) if (u & ~d).bit_count() > p)

@cache
def eligible(k, a, b):
    p = k.bit_count() + a + b
    if not p:
        return (1 << 512) - 1
    if p > 8:
        return 0
    u = union[k] | (X if a else 0) | (Y if b else 0)
    z = strict(u, p)
    if a:
        z &= eligible(k, a-1, b)
    if b:
        z &= eligible(k, a, b-1)
    bits = k
    while bits and z:
        bit = bits & -bits
        z &= eligible(k ^ bit, a, b)
        bits ^= bit
    return z

# templates[C][D,p,a,b] counts patterns before choosing the a and b
# axis labels. Strict Hall permits at most two extras on either axis.
templates = [Counter() for _ in range(512)]
for k in range(1024):
    for a in range(3):
        for b in range(3):
            p = k.bit_count() + a + b
            u = union[k] | (X if a else 0) | (Y if b else 0)
            z = eligible(k, a, b)
            while z:
                bit = z & -z
                d = bit.bit_length()-1
                z ^= bit
                lo = d | u
                free = rows ^ lo
                t = free
                while True:
                    templates[lo | t][d, p, a, b] += 1
                    if not t:
                        break
                    t = (t-1) & free

@cache
def flat_counts(c, m, n):
    counts = Counter()
    for (d, p, a, b), v in templates[c].items():
        w = v * comb(m, a) * comb(n, b)
        if w:
            counts[d, p] += w
    assert counts[c, 0] == 1
    return tuple((d, p, v) for (d, p), v in counts.items())

# F = A^{-1}, H* = F B, A_e = (-1)^e [e+1]_x, B_e = (-x)^e.
# Bottom-up inversion on R(c) plus k coloops. In the last step for H*,
# combine the top term F(top) with the other terms, replacing [e+1] by [e].
def solve(c, k, m, n, dual=False):
    return inversion(c, k, m if (c & X) == X else 0,
                     n if (c & Y) == Y else 0, dual)

@cache
def inversion(c, k, m, n, dual):
    q = c.bit_count() + k
    if q == 0:
        return (1,)
    sums = [[0]*(d+1) for d in range(q)]
    for d, p, mult in flat_counts(c, m, n):
        for j in range(k+1):
            h = d.bit_count() + p + j
            if h == q:
                assert (c, 0, k) == (d, p, j)
                continue
            weight = mult * comb(k, j)
            f = solve(d, p+j, m, n)
            for i, v in enumerate(f):
                sums[h][i] += weight*v
    out = [0]*(q+1-int(dual))
    for h, s in enumerate(sums):
        e = q-h
        sign = 1 if e % 2 else -1
        for i, v in enumerate(s):
            for j in range(e+1-int(dual)):
                out[i+j] += sign*v
    assert out == out[::-1] and min(out) >= 0
    return tuple(out)

def gamma(h):
    g = []
    for i in range(5):
        g.append(h[i] - sum(v*comb(8-2*j, i-j) for j, v in enumerate(g)))
    assert all(h[i] == sum(g[j]*comb(8-2*j, i-j)
                           for j in range(5) if j <= i <= 8-j)
               for i in range(9))
    return tuple(g)

grid = {}
for m in range(1, 6):
    for n in range(m, 6):
        g = gamma(solve(rows, 0, m, n, True))
        grid[m, n] = grid[n, m] = g
        print("G", (m, n), g, flush=True)
assert grid[1, 1] == (45633,11664956,182440600,392414750,69493807)
assert grid[1, 2] == (72018,18369889,286850006,616163118,108987655)

def diff(m, n, i, j):
    return tuple(sum((-1)**(i+j-a-b)*comb(i,a)*comb(j,b)*grid[m+a,n+b][h]
                     for a in range(i+1) for b in range(j+1)) for h in range(5))

def signed(g):
    def ev(p, q):
        return sum(v*p**i*q**(4-i) for i, v in enumerate(g))
    return (g[4], -ev(-3,1), ev(-1,4), -ev(-1,22), g[0])

groups = {
    "corner": {(m,n): grid[m,n] for m,n in [(1,1),(1,2),(2,2)]},
    "strip1": {j: diff(1,3,0,j) for j in range(3)},
    "strip2": {j: diff(2,3,0,j) for j in range(3)},
    "bulk": {(i,j): diff(3,3,i,j) for i in range(3) for j in range(3)}
}
for name, group in groups.items():
    print(name, "Newton coefficients", group)
    signs = [signed(g) for g in group.values()]
    print(name, "signed componentwise minima", tuple(map(min, zip(*signs))))
    for key, g in group.items():
        if min(signed(g)) <= 0:
            print("nonstrict", name, key, signed(g))

def bin2(k):
    return (1, k, k*(k-1)//2)
bulk = groups["bulk"]
print("bulk expansion also fits both small strips and corner:",
      all(g == tuple(sum(bin2(m-3)[i]*bin2(n-3)[j]*v[h]
                         for (i,j), v in bulk.items()) for h in range(5))
          for (m,n), g in grid.items()))
```
