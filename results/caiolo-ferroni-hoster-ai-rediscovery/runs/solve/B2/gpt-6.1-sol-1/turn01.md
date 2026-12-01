```python
import itertools, math, collections
import numpy as np
import sympy as sp

def affine_flags(q, m):
    N1 = q**4
    N2 = q**3 * (q**3 + q*q + q + 1)
    N3 = q*q * (q*q + 1) * (q*q + q + 1)
    B2, B3 = math.comb(m, 2), math.comb(m, 3)
    return {
        0: 1,
        1: N1 + m,
        2: N2 + N1*m + B2,
        4: N3 + N1*B2 + B3,
        3: q*N2 + 2*N1*m + 2*B2,
        5: q*q*N3 + m*q*q*(q*q+1) + 3*N1*B2 + 3*B3,
        6: (q*q+q)*N3 + m*q**4*(q*q+1) + 3*N1*B2 + 3*B3,
        7: q*(q*q+q)*N3 + 2*m*q**4*(q*q+1) + 6*N1*B2 + 6*B3,
    }

def flag_h(alpha):
    return [
        sum((-1)**((s ^ t).bit_count()) * alpha[t]
            for t in alpha if t & s == t)
        for s in range(len(alpha))
    ]

def desc(p):
    return sum(1 << j for j in range(len(p)-1) if p[j] > p[j+1])

reps = {}
for p in itertools.permutations(range(4)):
    reps.setdefault(desc(p), p)

def shuffles(a, b):
    if not a:
        yield b
    elif not b:
        yield a
    else:
        for c in shuffles(a[1:], b):
            yield (a[0],) + c
        for c in shuffles(a, b[1:]):
            yield (b[0],) + c

def product_table(coloop):
    out = [collections.Counter() for _ in range(1 << (7+coloop))]
    for da, a in reps.items():
        for db, b0 in reps.items():
            b = tuple(i+4 for i in b0)
            for p in shuffles(a, b):
                if coloop:
                    for k in range(9):
                        pp = p[:k] + (8,) + p[k:]
                        out[desc(pp)][(da, db)] += 1
                else:
                    out[desc(p)][(da, db)] += 1
    return out

tables = {c: product_table(c) for c in (0, 1)}

def gamma_from_beta(beta, r):
    g = [0] * ((r-1)//2 + 1)
    for s in range(1 << max(r-2, 0)):
        if not s & (s << 1):
            g[s.bit_count()] += beta[((1 << (r-1))-1) ^ s]
    return g

found = []
for q in (3, 7, 17, 37, 47, 81, 97, 149, 512, 1009, 10007):
    b = flag_h(affine_flags(q, (q*q+1)//2))
    for c, tab in tables.items():
        beta = [
            sum(mult*b[a]*b[d] for (a, d), mult in row.items())
            for row in tab
        ]
        for r in range(5, 9+c):
            g = gamma_from_beta(beta, r)
            roots = np.roots([float(v/max(g)) for v in reversed(g)])
            if any(abs(z.imag) > 1e-7 for z in roots):
                found.append((q, c, r, g))
                print("CANDIDATE", q, c, r, "gamma", g, "roots", roots)

print("Candidate count:", len(found))
if not found:
    print("No candidates in these affine direct-sum/truncation cases.")
```

