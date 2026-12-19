```python
from math import factorial

tails = [(4, 1, 1), (3, 2, 1), (2, 2, 2)]
targets = [(m, t, (m-1, m-2, m-3) + t) for m in (7, 8, 9) for t in tails]
N = 27  # Bounds each y-degree of every Schur polynomial tested.
B = 1 << 112
assert 2 * 2**18 * 9**N < B  # Balanced base-B recovery of both constant terms.

def det_plan(lam):
    plan = []
    for mask in range(1, 1 << 6):
        i = 6 - mask.bit_count()
        terms, sign = [], 1
        for j in range(6):
            if mask & (1 << j):
                r = lam[i] - i + j
                if r >= 0:
                    terms.append((mask ^ (1 << j), r, sign))
                sign = -sign
        plan.append(terms)
    return plan

def jacobi_trudi(h, plan):
    minors = [1]
    for terms in plan:
        v = 0
        for sub, r, sign in terms:
            if sign == 1:
                v += minors[sub] * h[r]
            else:
                v -= minors[sub] * h[r]
        minors.append(v)
    return minors[-1]

plans = [det_plan(lam) for _, _, lam in targets]
H = max(lam[0]+5 for _, _, lam in targets)
grids = [[[0]*(N+1) for _ in range(N+1)] for _ in targets]
for x in range(N+1):
    for y in range(x+1):
        h = [1] + [0]*H
        for z in (x, y, 1):
            for a in range(3):
                for r in range(1, H+1):
                    h[r] += (z * h[r-1]) << (112*a)
        for grid, plan in zip(grids, plans):
            grid[x][y] = grid[y][x] = jacobi_trudi(h, plan)

# Exact interpolation on 0,...,N in the falling-factorial basis.
fall = [[1]]
for j in range(N):
    f = [0]*(j+2)
    for i, c in enumerate(fall[-1]):
        f[i] -= j*c
        f[i+1] += c
    fall.append(f)
facts = [factorial(j) for j in range(N+1)]

def interpolate(vals):
    out = [0]*(N+1)
    for f, fac in zip(fall, facts):
        c, rem = divmod(vals[0], fac)
        assert rem == 0
        for i, v in enumerate(f):
            out[i] += c*v
        vals = [b-a for a, b in zip(vals, vals[1:])]
    return out

# Delta at q=B, keeping the Laurent exponents of y1,y2 explicit.
delta = {(0, 0): 1}
E = [(1, 0), (0, 1), (0, 0)]
for i in range(3):
    for j in range(3):
        if i == j:
            continue
        u, v = E[i][0]-E[j][0], E[i][1]-E[j][1]
        for a in range(3):
            new = delta.copy()
            for (p, r), c in delta.items():
                key = (p+u, r+v)
                new[key] = new.get(key, 0) - (c << (112*a))
            delta = new

def unpack(v, degree_bound):
    out = []
    for _ in range(degree_bound+1):
        c = (v + B//2) % B - B//2
        out.append(c)
        v = (v-c)//B
    assert v == 0
    while out and out[-1] == 0:
        out.pop()
    return out

def mul(f, g):
    if not f or not g:
        return []
    out = [0]*(len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            out[i+j] += a*b
    return out

def exquo(f, g):
    r = f[:]
    out = [0]*max(0, len(f)-len(g)+1)
    for j in reversed(range(len(out))):
        out[j], rem = divmod(r[j+len(g)-1], g[-1])
        assert rem == 0
        for i, c in enumerate(g):
            r[j+i] -= out[j]*c
    assert not any(r)
    return out

den = unpack(delta[0, 0], 18)
print("CT(Delta), ascending coefficients:", den, flush=True)
for (m, tail, lam), grid in zip(targets, grids):
    rows = [interpolate(row) for row in grid]
    # coeff[b][a] = [y1^a y2^b] s_lambda[Z] at q=B.
    coeff = [interpolate(col) for col in zip(*rows)]
    value = sum(c * coeff[m-v][m-u] for (u, v), c in delta.items()
                if 0 <= m-u <= N and 0 <= m-v <= N)
    num = unpack(value, 6*m+18)
    cell = [1]
    for leg in range(3):
        for arm in range(m):
            cell = mul(cell, [1]*(arm+1+3*leg))
    poly = exquo(mul(num, cell), den)
    D = sum(arm+3*(leg+1)-1 for leg in range(3) for arm in range(m))
    assert len(poly) <= D+1
    poly += [0]*(D+1-len(poly))
    assert poly == poly[::-1]
    support = [i for i, c in enumerate(poly) if c]
    neg = [(i, c) for i, c in enumerate(poly) if c < 0]
    if support:
        lo, hi = support[0], support[-1]
        print("m,tail =", m, tail, "support endpoints =", (lo, hi),
              "internal zeros =", hi-lo+1-len(support),
              "first four =", poly[lo:lo+4], "maximum =", max(poly),
              "negative (d,value) =", neg, flush=True)
    else:
        print("m,tail =", m, tail, "identically zero", flush=True)
```
