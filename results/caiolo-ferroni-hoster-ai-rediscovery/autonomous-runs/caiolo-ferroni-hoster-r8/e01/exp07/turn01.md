```python
from math import comb, gcd
from functools import reduce
from itertools import accumulate
import sympy as sp

z = sp.Symbol("z")

def dowling(R, m):
    c, T = [1], [[1]]
    for r in range(1, R + 1):
        a = 1 + (r - 1)*m
        c = [a*v + w for v, w in zip(c + [0], [0] + c)]
        delta = [0]*(r + 1)
        for k in range(r - 1):
            for j, v in enumerate(T[k]):
                w = c[k]*v
                delta[j + 1] += w
                delta[j + r - k] -= w
        T.append(list(accumulate(delta))[:r])
        h = T[r].copy()
        for k in range(r):
            for j, v in enumerate(T[k]):
                h[j] += c[k]*v
        assert h == h[::-1] and h[0] == c[0]
        g = []
        for j in range((r - 1)//2 + 1):
            g.append(h[j] - sum(v*comb(r - 1 - 2*i, j - i)
                                  for i, v in enumerate(g)))
        yield r, g

def variations(signs):
    s = [a for a in signs if a]
    return sum(a != b for a, b in zip(s, s[1:]))

def sturm(g):
    f = sp.Poly.from_list(g[::-1], z, domain=sp.ZZ)
    f = f.sqf_part()
    chain = [f, f.diff()]
    while not chain[-1].is_zero:
        a, b = chain[-2:]
        rem = -a.prem(b if b.LC() > 0 else -b)
        if rem.is_zero:
            break
        chain.append(rem.primitive()[1])
    inf = [int(sp.sign(p.LC()))*(-1)**p.degree() for p in chain]
    zero = [int(sp.sign(p.TC())) for p in chain]
    return f.degree(), variations(inf), variations(zero)

def grid_count(g, r, bits):
    d = len(g) - 1
    content = reduce(gcd, g)
    co = [v//content for v in reversed(g)]
    last, changes = 1, 0
    for e in range(-r - 2, 15):
        for a in range(1 << bits, 2 << bits):
            u, s = -(a << max(e - bits, 0)), max(bits - e, 0)
            v = co[0]
            for j in range(1, d + 1):
                v = v*u + (co[j] << (s*j))
            if v:
                sign = 1 if v > 0 else -1
                changes += sign != last
                last = sign
                if changes == d:
                    return d
    return changes + (last != (-1)**d)

orders = [1, 2, 3, 4, 5, 7, 10, 16, 31, 64, 127, 1024, 10**6]
ranks = set(range(8, 65)) | {72, 80}
total = 0
for m in orders:
    for r, g in dowling(max(ranks), m):
        if r not in ranks:
            continue
        d = len(g) - 1
        assert min(g) > 0
        if (r, m) in {(8, 1), (11, 7)}:
            print("example (r,m), gamma ascending, (sqf degree,V(-inf),V(0)):",
                  (r, m), g, sturm(g), flush=True)
        for bits in (2, 4, 6):
            if grid_count(g, r, bits) == d:
                break
        else:
            sd, va, vb = sturm(g)
            print("Sturm fallback", (r, m), (d, sd, va, vb), flush=True)
            if va - vb != sd:
                print("COUNTEREXAMPLE gamma ascending:", g, flush=True)
                raise SystemExit
        total += 1
    print("order", m, "finished;", total, "pairs certified", flush=True)
```
