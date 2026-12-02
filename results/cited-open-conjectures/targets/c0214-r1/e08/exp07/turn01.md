```python
from itertools import combinations, product
from functools import cache
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, factorial, lcm

@cache
def B(n, k):
    return comb(n, k) if 0 <= k <= n else 0

def complement(N, nu):
    return tuple(i for i in range(N, 0, -1) if i not in nu)

def geometry(mu, lam):
    if len(mu) > len(lam) or any(x > y for x, y in zip(mu, lam)):
        return 0, 0, False
    cells = {(i, i+k) for i, a in enumerate(lam)
             for k in range(mu[i] if i < len(mu) else 0, a)}
    if not cells:
        return 0, 0, False
    height = {}
    for i, j in sorted(cells):
        height[i, j] = 1 + max(height.get((i-1, j), 0), height.get((i, j-1), 0))
    todo = [next(iter(cells))]
    seen = set(todo)
    while todo:
        i, j = todo.pop()
        for v in ((i-1,j), (i+1,j), (i,j-1), (i,j+1)):
            if v in cells and v not in seen:
                seen.add(v)
                todo.append(v)
    return len(cells), max(height.values()), len(seen) == len(cells)

# A row is an east/north lattice path, with east steps at filling value + row.
# Free diagonal starts must take their first step east.
@cache
def free(t, p, j, a):
    f = tuple(B(a-1+t+j-1-y, a-1) for y in range(p+1, t+j))
    total, doubled_prefix = 0, []
    for z in f:
        doubled_prefix.append(2*total + z)
        total += z
    return f, tuple(doubled_prefix), total

@cache
def Q(t, p, i, a, j, b):
    f, _, x = free(t, p, i, a)
    _, g, y = free(t, p, j, b)
    return x*y - sum(u*v for u, v in zip(f, g))

def omega(t, mu, lam):
    p, q = len(mu), len(lam)
    assert (q-p) % 2 == 0
    n = p+q
    A = [[0]*n for _ in range(n)]
    E = list(range(0, 2*p, 2)) + list(range(2*p, n))
    for j, a in enumerate(lam):
        e = E[j]
        for k in range(j+1, q):
            A[e][E[k]] = Q(t, p, j+1, a, k+1, lam[k])
        for i, b in enumerate(mu):
            s = 2*i+1
            v = B(t-1+j-i+a-b, a-b)
            if e < s:
                A[e][s] = v
            else:
                A[s][e] = -v
    # Fraction-free Pfaffian, ordered endpoint/source pairs first.
    prev = 1
    for k in range(0, n-2, 2):
        u, v = A[k], A[k+1]
        pivot = u[k+1]
        assert pivot > 0, (t, mu, lam, k, pivot)
        for i in range(k+2, n-1):
            row, x, y = A[i], u[i], v[i]
            for j in range(i+1, n):
                row[j] = (pivot*row[j] - x*v[j] + y*u[j]) // prev
        prev = pivot
    return A[-2][-1]

def interpolate(mu, lam, m, h):
    # Reciprocity gives the first h values, at 1-h,...,0.
    w = [0]*h + [omega(t, mu, lam) for t in range(1, m-h+2)]
    dif = []
    while w:
        dif.append(w[0])
        w = [b-a for a, b in zip(w, w[1:])]
    # Translate the forward differences from 1-h to 0.
    c = [sum(B(h-1, j)*dif[k+j] for j in range(min(h, m+1-k)))
         for k in range(m+1)]
    assert c[0] == 0 and c[1] == 1 and min(c[1:]) > 0
    t = m-h+2
    assert sum(z*B(t, k) for k, z in enumerate(c)) == omega(t, mu, lam)
    return c

def direct_chains(mu, lam):
    # Independent row-major zeta sweep; no connectivity filter on intermediates.
    N = lam[0]
    mask = lambda a: sum(1 << (x-1) for x in a)
    edges = defaultdict(list)
    for s in range(1 << N):
        a = tuple(j+1 for j in range(N-1, -1, -1) if (s >> j) & 1)
        if not len(mu) <= len(a) <= len(lam):
            continue
        if any(x > y for x, y in zip(mu, a)) or any(x > y for x, y in zip(a, lam)):
            continue
        for i, x in enumerate(a+(0,)):
            if i == len(lam) or x == lam[i] or (i and a[i-1] <= x+1):
                continue
            dst = (s ^ (1 << x)) ^ ((1 << (x-1)) if x else 0)
            edges[i, x].append((s, dst))
    groups = [edges[key] for key in sorted(edges)]
    v = [0]*(1 << N)
    v[mask(mu)] = 1
    c = [0]
    for _ in range(sum(lam)-sum(mu)):
        w = v.copy()
        for group in groups:
            for a, b in group:
                w[b] += w[a]
        v = [b-a for a, b in zip(v, w)]
        c.append(v[mask(lam)])
    return c

def compute(N, mu, nu, verify=False):
    lam = complement(N, nu)
    m, h, connected = geometry(mu, lam)
    if not connected:
        return None
    c = interpolate(mu, lam, m, h)
    if verify:
        assert c == direct_chains(mu, lam)
    D = lcm(*range(1, m+1))
    S = sum((1 if k % 2 else -1)*(D//k)*c[k] for k in range(1, m+1))
    L = Fraction(S, D)
    # Ordinary coefficients, all multiplied by m!, by falling-factorial Horner.
    scale = factorial(m)
    coeff = [c[m]]
    for k in range(m-1, -1, -1):
        coeff = [scale//factorial(k)*c[k] - k*coeff[0]] + [
            a-k*b for a, b in zip(coeff, coeff[1:])] + [coeff[-1]]
    assert coeff[0] == 0 and coeff[1]*D == S*scale
    bad = [i for i, a in enumerate(coeff) if a < 0]
    if bad:
        print("NEGATIVE", N, "mu", mu, "nu", nu, "lambda", lam,
              "coefficients", [(i, str(Fraction(coeff[i], scale))) for i in bad],
              "D", D, "S", S, "c_0,...,c_m", c, flush=True)
        raise SystemExit
    if verify:
        print("SEED", "lambda", lam, "mu", mu, "m,h", (m,h), "D", D, "S", S,
              "L", str(L), "Omega(1,2,3)", [sum(B(t,k)*v for k,v in enumerate(c))
              for t in (1,2,3)], "direct chains agree throughout", flush=True)
    return L, m, sum(a == 0 for a in coeff[1:])

seed = ((8,3,2,1), (5,4,3,2))
seed_result = compute(16, *seed, verify=True)

def run(name, N, cuts, pairs):
    rows = []
    skipped = 0
    for a, b in pairs:
        res = seed_result if N == 16 and {a,b} == set(seed) else compute(N, a, b)
        if res is None:
            skipped += 1
        else:
            rows.append((*res, a, b))
    if not rows:
        print(name, "no connected pairs", flush=True)
        return
    lo = min(x[0] for x in rows)
    hi = max(x[0] for x in rows)
    print(name, "connected", len(rows), "skipped", skipped, "degrees checked",
          sum(x[1] for x in rows), "zeros in positive degrees", sum(x[2] for x in rows),
          "min L", str(lo), "minimizers", [(x[3],x[4]) for x in rows if x[0]==lo],
          "max L", str(hi), "equal-cut-area pairs", sum(sum(x[3])==sum(x[4]) for x in rows),
          flush=True)
    controls = {a: compute(N,a,a) for a in {a for *_, x,y in rows for a in (x,y)}}
    signs = Counter()
    ratios = []
    for L, m, zeros, a, b in rows:
        if controls[a] and controls[b]:
            low = min(controls[a][0], controls[b][0])
            signs[(L > low) - (L < low)] += 1
            ratios.append((L/low, a, b))
    if ratios:
        z,a,b = min(ratios)
        print(name, "cross versus smaller self L: (<,=,>)",
              tuple(signs[i] for i in (-1,0,1)), "minimum ratio", str(z), a,b, flush=True)
    free.cache_clear()
    Q.cache_clear()

# Subtracting (4,3,2,1) from these cuts gives the 4-by-4 partitions.
cuts = [tuple(reversed(a)) for a in combinations(range(1,9),4)]
run("square N=16", 16, cuts,
    [(a,b) for a,b in combinations(cuts,2) if sum(a)==sum(b)])

for r in (2,3,4):
    words = list(product(("011001","100110"), repeat=r))
    cuts = [tuple(i for i,c in reversed(list(enumerate("".join(w),1))) if c=="1")
            for w in words]
    pairs = [(cuts[i],cuts[j]) for i,j in combinations(range(len(words)),2)
             if any(a==b for a,b in zip(words[i],words[j]))]
    run(f"mixed blocks r={r}", 6*r+4, cuts, pairs)
```
