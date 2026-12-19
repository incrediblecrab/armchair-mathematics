```python
from functools import cache
from math import comb
from operator import mul

@cache
def T(d, k):
    return sum(comb(d, j) for j in range(max(0, k), d + 1))

def katona(d, t):
    if d < t:
        return 0
    free = (d - t) % 2
    return (1 << free) * T(d - free, (d - free + t) // 2)

p = q = r = s = 16
a, b = p + 2*r, q + 2*s
n, quota = a + b + 1, p + r
products = [katona(d, p) * katona(n-d, q) for d in range(n+1)]
B = max(products)
print("n, product benchmark, maximizing first-block sizes:", n, B,
      [d for d, v in enumerate(products) if v == B])

# Gate descriptor: marked width d, include-z bit z, first positive
# threshold h, cap c. Successive thresholds h,...,h+c-1 earn credits.
off = (0, 0, 1, 0)
def credit(G, k):
    d, z, h, c = G
    ramp = lambda j: min(c, max(0, j-h+1))
    return ramp(k) - ramp(d+z-k)

def gates(widths, caps, all_thresholds):
    out = [off]
    for d in widths:
        for z in (0, 1):
            m = d + z
            for c in caps:
                lo, hi = (m+1)//2 + 1, m-c+1
                if lo > hi:
                    continue
                hs = range(lo, hi+1) if all_thresholds else sorted({lo, (lo+hi)//2, hi})
                for h in hs:
                    G = (d, z, h, c)
                    f = [credit(G, k) for k in range(m+1)]
                    assert all(f[k] == -f[m-k] for k in range(m+1))
                    assert all(y-x in (0, 1) for x, y in zip(f, f[1:]))
                    out.append(G)
    return out

def vectors(G, C):
    d, z, _, _ = G
    vals = range(-C, C+1)
    H = {}
    for bit in (0, 1):
        for u in vals:
            row = dict.fromkeys(vals, 0)
            for k in range(d+1):
                # k marked positions disagree with this block's private quota.
                v = credit(G, k + z*bit)
                row[v] += comb(d, k) * T(a-d, quota-u-(d-k))
            for v in vals:
                H[bit, u, v] = row[v]
    X = tuple(H[1-e, u, v] for e in (0, 1) for u in vals for v in vals)
    Y = tuple(H[e, v, u] for e in (0, 1) for u in vals for v in vals)
    return X, Y

def direct(f, g):
    D, zx, _, _ = f
    A, zy, _, _ = g
    return sum(comb(A, i) * comb(D, j)
               * T(a-A, p+r-credit(f, j+zx*e)-i)
               * T(b-D, q+s-credit(g, A-i+zy*(1-e))-D+j)
               for e in (0, 1) for i in range(A+1) for j in range(D+1))

def marginal_gain(G):
    d, z, _, _ = G
    m = d+z
    return ((1 << (n-a-m)) *
            sum(comb(m, k) * T(a, quota-credit(G, k)) for k in range(m+1))
            - (1 << (n-a)) * T(a, quota))

def scan(label, gs):
    C = max(G[3] for G in gs)
    xy = [vectors(G, C) for G in gs]
    stats = {}
    for j, g in enumerate(gs):
        x = xy[j][0]
        for i in range(j+1):  # swapping the blocks and complementing preserves size
            f = gs[i]
            N = sum(map(mul, x, xy[i][1]))
            key = tuple(sorted((f[3], g[3])))
            t = stats.setdefault(key, [0, 0, 0, -1, None])
            t[0] += 1
            t[1] += N > B
            t[2] += N == B
            if N > t[3]:
                t[3:] = [N, (f, g)]
    print(label, "gate descriptors per side:", len(gs))
    print("caps | unordered pairs, positive, tied | best N-B | X gate, Y gate | standalone count gains")
    for key, (tested, wins, ties, N, (f, g)) in sorted(stats.items()):
        assert direct(f, g) == N
        print(key, (tested, wins, ties), N-B, f, g, (marginal_gain(f), marginal_gain(g)))

assert direct(off, off) == 2*T(48, 32)**2 == B
scan("Exhaustive one-credit", gates(range(49), [1], True))
scan("Independent multilevel caps and widths",
     gates([1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 40, 47, 48], [1, 2, 3, 4], False))
```
