```python
import itertools, math, random, time
import numpy as np
import sympy as sp

x = sp.Symbol("x")
rng = random.Random(731943)

def gf2_rank(vectors):
    basis = {}
    for v in vectors:
        while v:
            p = v.bit_length() - 1
            if p in basis:
                v ^= basis[p]
            else:
                basis[p] = v
                break
    return len(basis)

def binary_flats(vectors):
    full = (1 << len(vectors)) - 1
    ambient = max(vectors).bit_length()
    hypers = {
        sum(1 << j for j, v in enumerate(vectors)
            if (a & v).bit_count() % 2 == 0)
        for a in range(1, 1 << ambient)
    }
    fs = {full}
    for h in sorted(hypers, key=int.bit_count):
        fs.update([f & h for f in fs])
    return sorted(
        (gf2_rank([v for j, v in enumerate(vectors) if f >> j & 1]), f)
        for f in fs
    )

def dual_chow_from_flats(ranked):
    r = ranked[-1][0]
    groups = [[] for _ in range(r + 1)]
    for rank, mask in ranked:
        if rank == 0:
            fpoly = [1]
        else:
            sums = [[0] * (k + 1) for k in range(rank)]
            for k in range(rank):
                dest = sums[k]
                for lower, poly in groups[k]:
                    if lower & mask == lower:
                        for j, a in enumerate(poly):
                            dest[j] += a
            fpoly = [0] * (rank + 1)
            for k, poly in enumerate(sums):
                sign = -((-1) ** (rank - k))
                for j, a in enumerate(poly):
                    for t in range(rank - k + 1):
                        fpoly[j + t] += sign * a
        groups[rank].append((mask, fpoly))
    h = [0] * (r + 1)
    for k in range(r + 1):
        for mask, poly in groups[k]:
            for j, a in enumerate(poly):
                h[j + r - k] += (-1) ** (r - k) * a
    assert h[-1] == 0
    h.pop()
    assert h == h[::-1], h
    return h

def gamma_of(h):
    d = len(h) - 1
    rem = list(h)
    gamma = []
    for i in range(d // 2 + 1):
        a = rem[i]
        gamma.append(a)
        for j in range(d - 2*i + 1):
            rem[i+j] -= a * math.comb(d - 2*i, j)
    assert not any(rem)
    return gamma

def gamma_bad(g):
    g = list(g)
    while len(g) > 1 and g[-1] == 0:
        g.pop()
    if len(g) <= 2:
        return False
    if len(g) == 3:
        return g[1] ** 2 < 4*g[0]*g[2]
    if len(g) == 4:
        d,c,b,a = g
        disc = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
        return disc < 0
    roots = np.polynomial.polynomial.polyroots(np.asarray(g, dtype=float))
    return any(abs(z.imag) > 1e-6*(1+abs(z.real)) for z in roots)

for r in range(2, 8):
    h = dual_chow_from_flats(binary_flats([1 << j for j in range(r)]))
    print("Boolean", r, h, "gamma", gamma_of(h))
print("U3,4:", dual_chow_from_flats(binary_flats([1,2,4,7])))

t0 = time.time()
records = []
found = None
for r in [5,6,7,8,9]:
    for extra in [2,3,4,5]:
        for trial in range(12):
            if time.time()-t0 > 230:
                break
            v = [1 << j for j in range(r)]
            v += rng.sample([a for a in range(1, 1 << r) if a not in v], extra)
            fs = binary_flats(v)
            if len(fs) > 4500:
                continue
            h = dual_chow_from_flats(fs)
            g = gamma_of(h)
            records.append((r, extra, len(fs), v, h, g))
            if gamma_bad(g):
                found = records[-1]
                break
        if found or time.time()-t0 > 230:
            break
    print("rank", r, "tested", len(records), "seconds", round(time.time()-t0, 2), flush=True)
    if found or time.time()-t0 > 230:
        break
print("FOUND", found)
print("TOTAL", len(records))
near = sorted(
    (g[1]**2/(4*g[0]*g[2]), r, extra, v, h, g)
    for r,extra,nf,v,h,g in records if len(g)==3 and g[2]>0
)
print("CLOSEST_QUADRATIC", near[:3])
```

