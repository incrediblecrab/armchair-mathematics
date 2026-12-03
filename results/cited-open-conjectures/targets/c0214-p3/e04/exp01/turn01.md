```python
from fractions import Fraction
from itertools import product
from math import factorial

def interval(n, p, a, b):
    U = {(i, j) for i in range(1, n + 1) for j in range(i, n + 1)}
    def tau(x):
        i, j = x
        return n + 1 - j, n + 1 - i
    A = {(i, j) for i, j in U
         if (i <= p and j <= n-p-a) or (i <= 5 and j <= n-5-b)}
    D = U - {tau(x) for x in A}
    assert A <= D
    cells = sorted(D - A)
    bits = {x: 1 << k for k, x in enumerate(cells)}
    full = (1 << len(cells)) - 1
    masks, reflected_complements = [0], [full]
    for x in cells:
        i, j = x
        pred = bits.get((i-1, j), 0) | bits.get((i, j-1), 0)
        src = [k for k, m in enumerate(masks) if m & pred == pred]
        masks.extend([masks[k] | bits[x] for k in src])
        reflected_complements.extend([reflected_complements[k] ^ bits[tau(x)] for k in src])
    idx = {m: k for k, m in enumerate(masks)}
    star = [idx[m] for m in reflected_complements]
    assert masks[0] == 0 and masks[-1] == full
    assert all(star[s] == k for k, s in enumerate(star))
    def partition(S):
        return tuple(v for i in range(1, n+1) if (v := sum(r == i for r, c in S)))
    unseen, sizes = set(cells), []
    while unseen:
        stack, size = [unseen.pop()], 0
        while stack:
            i, j = stack.pop()
            size += 1
            for y in ((i-1,j), (i+1,j), (i,j-1), (i,j+1)):
                if y in unseen:
                    unseen.remove(y)
                    stack.append(y)
        sizes.append(size)
    return cells, masks, idx, star, partition(D), partition(A), sorted(sizes)

def compute(key):
    cells, masks, idx, star, lam, mu, sizes = interval(*key)
    d, N = len(cells), len(masks)
    edges = []
    for k in range(d):
        bit = 1 << k
        edges.append([(i, idx[m ^ bit]) for i, m in enumerate(masks)
                      if m & bit and (m ^ bit) in idx])

    # In each weak step, insert new cells in a fixed linear extension.
    v = [1] + [0]*(N-1)
    values = [0]
    while len(values) <= d+1:
        w = v.copy()
        for layer in edges:
            for dst, src in layer:
                w[dst] += w[src]
        values.append(sum(x*w[s] for x, s in zip(v, star)))
        values.append(sum(x*w[s] for x, s in zip(w, star)))
        v = w
    assert values[:3] == [0, 1, N]

    # Omega(t) = sum_j C_j binom(t,j); store monomial coefficients scaled by d!.
    diffs = values[:d+1]
    C = []
    while diffs:
        C.append(diffs[0])
        diffs = [y-x for x, y in zip(diffs, diffs[1:])]
    assert all(c > 0 for c in C[1:])
    den = factorial(d)
    coeff, falling = [0]*(d+1), [1]
    for j, c in enumerate(C):
        scale = c*(den // factorial(j))
        for r, h in enumerate(falling):
            coeff[r] += scale*h
        falling = [x-j*y for x, y in zip([0]+falling, falling+[0])]
    assert sum(h*(d+1)**r for r, h in enumerate(coeff)) == den*values[d+1]
    assert all(h == 0 for h in coeff[:len(sizes)])
    return dict(key=key, d=d, N=N, lam=lam, mu=mu, sizes=sizes, C=C,
                linear=Fraction(coeff[1], den), values=values[:4],
                neg=[r for r,h in enumerate(coeff) if h < 0],
                zero=[r for r,h in enumerate(coeff) if h == 0])

def direct_proper_chains(result):
    # Independent of the reflection split and interpolation: union of lower
    # intervals obtained by deleting one maximal cell, using inclusion-exclusion.
    cells, masks, idx, *_ = interval(*result["key"])
    down = []
    for m in masks:
        corners = 0
        bits = m
        while bits:
            bit = bits & -bits
            bits ^= bit
            if (m ^ bit) in idx:
                corners |= bit
        pos, neg = [], []
        s = corners
        while s:
            (pos if s.bit_count() % 2 else neg).append(idx[m ^ s])
            s = (s-1) & corners
        down.append((pos, neg))
    h = [1] + [0]*(len(masks)-1)
    counts = [0]
    for _ in cells:
        weak = h.copy()
        for i, (pos, neg) in enumerate(down):
            weak[i] += sum(weak[k] for k in pos) - sum(weak[k] for k in neg)
        h = [x-y for x, y in zip(weak, h)]
        counts.append(h[-1])
    L = sum(Fraction((-1)**(j-1)*counts[j], j) for j in range(1,len(counts)))
    assert counts == result["C"] and L == result["linear"]
    return counts

controls = []
for n, p in product((14,16), (2,3)):
    group = []
    for a,b in ((0,0),(0,1),(0,2),(1,0),(2,0)):
        r = compute((n,p,a,b))
        group.append((a,b,len(r["sizes"]),str(r["linear"])))
        controls.append(r)
    print("controls (n,p) =", (n,p), "(a,b,components,linear) =", group, flush=True)

tested = []
for key in product((14,16),(2,3),(1,2),(1,2)):
    r = compute(key)
    tested.append(r)
    print(key, "d,ideals =", (r["d"],r["N"]), "components =", len(r["sizes"]),
          "linear =", r["linear"], "negative degrees =", r["neg"],
          "zero degrees =", r["zero"], flush=True)

minimum = min(tested, key=lambda r:r["linear"])
print("total nonconstant coefficients =", sum(r["d"] for r in tested))
print("minimum:", {k:minimum[k] for k in ("key","lam","mu","linear","values")})
for r in [minimum] + [s for s in controls+tested if s["neg"] and s is not minimum]:
    C = direct_proper_chains(r)
    print("proper-chain verification:", r["key"], "lambda =", r["lam"], "mu =", r["mu"],
          "linear =", r["linear"], "C_1,C_2,C_d =", (C[1],C[2],C[-1]), flush=True)
    if r["neg"]:
        print("all C_j, j=1..d:", C[1:])
```
