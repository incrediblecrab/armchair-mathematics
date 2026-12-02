```python
from collections import Counter
from functools import lru_cache
from math import isqrt, prod
from sympy import factorint

BASE, STEP = 22702, 2134440

def factors(m):
    f = {int(p): int(e) for p, e in factorint(m).items()}
    assert prod(p**e for p, e in f.items()) == m
    return f

def obstruction(f):
    return min((p for p, e in f.items() if p % 4 == 3 and e % 2), default=None)

@lru_cache(None)
def prime_pair(p):
    if p == 2:
        return 1, 1
    assert p % 4 == 1
    g = 2
    while pow(g, (p - 1) // 2, p) != p - 1:
        g += 1
    a, b = p, pow(g, (p - 1) // 4, p)
    while b*b > p:
        a, b = b, a % b
    c = isqrt(p - b*b)
    assert b*b + c*c == p
    return b, c

def witness(t, w, f):
    u, v = 1, 0
    for p, e in sorted(f.items()):
        if p % 4 == 3:
            assert e % 2 == 0
            s = p**(e//2)
            u, v = s*u, s*v
        else:
            a, b = prime_pair(p)
            for _ in range(e):
                u, v = u*a - v*b, u*b + v*a
    if u % 2 == 0:
        u, v = v, u
    u = u if u % 5 == 1 else -u
    v = v if v % 5 == 1 else -v
    assert u*u + v*v + 25*w*w == t
    assert u % 10 == (v + 5*w) % 10 == (v - 5*w) % 10 == 1
    x, y, z = (u-1)//10, (v+5*w-1)//10, (v-5*w-1)//10
    n = (t-2)//20
    assert x*(5*x+1) + y*(5*y+1)//2 + z*(5*z+1)//2 == n
    return (u, v, w), (x, y, z)

forced = {1: 3, 2: 3, 7: 3, 3: 7, 5: 11, 6: 11}
assert STEP % 8 == 0
for w in (0, 4, 8):
    assert (BASE - 25*w*w) % 8 == 6
for w, p in forced.items():
    r = BASE - 25*w*w
    assert STEP % (p*p) == 0 and r % p == 0 and r % (p*p) != 0

counts, hist = Counter(), Counter()
refined, hardest = [], []
max_w = -1
for k in range(100, 10100):
    t = BASE + STEP*k
    n = (t-2)//20
    assert t == 20*n + 2 and t % 4 == 2
    ft = factors(t//2)
    if any(e > 1 for e in ft.values()):
        counts["not squarefree"] += 1
        continue
    if len(ft) == 1:
        counts["t/2 prime"] += 1
        continue
    counts["eligible"] += 1
    blocked = []
    limit = isqrt(t)//5
    for w in range(9, limit+1):
        r = t - 25*w*w
        f = factors(r)
        p = obstruction(f)
        if p is not None:
            blocked.append((w, p, f[p]))
            continue
        uvw, xyz = witness(t, w, f)
        hist[w] += 1
        if k % 529 == 0:
            assert w > 9
            refined.append((k, w))
        if w >= max_w:
            if w > max_w:
                max_w, hardest = w, []
            hardest.append(dict(k=k, t=t, n=n, t_over_2=ft, limit=limit,
                                residual=r, residual_factors=f, uvw=uvw, xyz=xyz))
        break
    else:
        initial = []
        for w in range(9):
            f = factors(t - 25*w*w)
            p = obstruction(f)
            assert p is not None
            initial.append((w, p, f[p]))
        cert = initial + blocked
        assert len(cert) == limit+1
        counts["exhausted"] += 1
        print("COUNTEREXAMPLE:", dict(k=k, t=t, n=n, t_over_2=ft,
                                      obstruction_by_w=cert), flush=True)

assert counts["eligible"] == sum(hist.values()) + counts["exhausted"]
assert counts["eligible"] + counts["not squarefree"] + counts["t/2 prime"] == 10000
print("counts:", dict(counts), "verified P witnesses:", sum(hist.values()),
      "exhausted:", counts["exhausted"])
print("least |w| histogram:", sorted(hist.items()))
print("largest least |w| cases:", hardest)
print("eligible k divisible by 529 and their least |w|:", refined)
```
