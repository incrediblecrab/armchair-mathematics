```python
from itertools import accumulate
from math import comb

# A real-root certificate for each factor can cover unbounded q, via
# Wagner's real-rootedness theorem for products of counting polynomials.
H = 128
F = {n: [] for n in range(7, H + 1)}
for k in range(H + 2):
    A = [[1] * (k - a + 1) for a in range(k + 1)]
    for n in range(3, H + 1):
        p = [list(accumulate(row)) for row in A]
        A = [[p[b][k-a-b] for b in range(k-a+1)] for a in range(k+1)]
        if n >= 7 and k <= n + 1:
            F[n].append(sum(map(sum, A)))

def gamma(n):
    s = n - 3
    w = [(-1)**j * comb(n+1, j) for j in range(n+2)]
    h = [sum(a*b for a, b in zip(F[n][i::-1], w)) for i in range(n+2)]
    assert h[s+1:] == [0]*4 and h[:s+1] == h[s::-1] and h[s] == 1
    g = []
    for i in range(s//2 + 1):
        g.append(h[i] - sum(a*comb(s-2*j, i-j) for j, a in enumerate(g)))
    return g

# Count distinct negative roots by opposite signs at rational endpoints.
# Every evaluation is an integer Horner evaluation with denominators cleared.
def root_certificate(g):
    r = len(g)-1
    exps = [a.bit_length()-b.bit_length() for a, b in zip(g, g[1:])]
    emin, emax = min(exps)-2, max(exps)+2
    tail = g[-2::-1]
    cache = {}
    def sign(u, b):
        if b:
            z = min(b, (u & -u).bit_length()-1)
            u, b = u >> z, b-z
        key = (u,b)
        if key not in cache:
            val, shift = g[-1], 0
            for c in tail:
                shift += b
                val = (c << shift) - u*val
            cache[key] = (val > 0) - (val < 0)
        return cache[key]
    for level in range(6):
        N = 1 << level
        signs = [1]  # x=0, for G(-x)
        for e in range(emin, emax+1):
            for j in range(N):
                u = (N+j) << max(0, e-level)
                z = sign(u, max(0, level-e))
                if z:
                    signs.append(z)
        signs.append((-1)**r)  # sign at sufficiently large x
        changes = sum(a != b for a,b in zip(signs, signs[1:]))
        if changes == r:
            return changes, level
    return changes, None

pos, rr, missing, levels = [], [], [], {}
total_roots = 0
for n in F:
    g = gamma(n)
    if min(g) <= 0:
        print("nonpositive factor gamma", n, [(i,a) for i,a in enumerate(g) if a <= 0])
        continue
    pos.append(n)
    changes, level = root_certificate(g)
    if level is None:
        missing.append((n, changes, len(g)-1))
    else:
        rr.append(n)
        total_roots += changes
        levels[level] = levels.get(level,0) + 1
    if n in (7,8,16,H):
        print("factor", n, "gamma" if n <= 16 else "first two gamma",
              g if n <= 16 else g[:2], "degree", len(g)-1,
              "certified sign changes", changes, "mesh level", level, flush=True)

print("factor lengths with strictly positive gamma:", len(pos), "of", H-6)
print("factor lengths with all gamma roots certified negative:", len(rr), "of", H-6)
print("certified roots total:", total_roots, "mesh level histogram:", levels)
print("inconclusive real-root certificates (n,sign changes,degree):", missing)
```
