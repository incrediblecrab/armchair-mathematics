```python
from collections import Counter
from fractions import Fraction
from math import ceil, floor, lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

start = monotonic()
edges = [(i, (i+1) % 5) for i in range(5)] + [(a, i) for a in (5, 6) for i in range(5)]
idx = {tuple(sorted(e)): j for j, e in enumerate(edges)}
m = len(edges)
full = (1 << m) - 1
def bits(p):
    return [j for j in range(m) if (p >> j) & 1]

adj = [[] for _ in range(7)]
for j, (u, v) in enumerate(edges):
    adj[u].append((v, j))
    adj[v].append((u, j))

cycles = set()
def dfs(s, v, used, mask):
    for w, j in adj[v]:
        if w == s and used.bit_count() >= 3:
            cycles.add(mask | (1 << j))
        elif w > s and not (used >> w) & 1:
            dfs(s, w, used | (1 << w), mask | (1 << j))
for s in range(7):
    dfs(s, s, 1 << s, 0)
cycles = sorted(cycles)
inc = np.array([[(C >> j) & 1 for j in range(m)] for C in cycles], dtype=int)

perms = []
for r in range(5):
    for sign in (-1, 1):
        for swap in range(2):
            f = [(r+sign*i) % 5 for i in range(5)] + [5+swap, 6-swap]
            perms.append([1 << idx[tuple(sorted((f[u], f[v])))] for u, v in edges])

branch = []
cuts = set()
for S in range(128):
    both = neither = cut = 0
    for j, (u, v) in enumerate(edges):
        cnt = ((S >> u) & 1) + ((S >> v) & 1)
        if cnt == 2: both |= 1 << j
        elif cnt == 0: neither |= 1 << j
        else: cut |= 1 << j
    branch.append((S.bit_count(), both, neither))
    cuts.add(cut)

seen = set()
survive = []
census = Counter()
for p in range(full+1):
    if p in seen: continue
    ids = bits(p)
    orbit = {sum(perm[j] for j in ids) for perm in perms}
    seen.update(orbit)
    F = min((p ^ c for c in cuts), key=lambda x: (x.bit_count(), x))
    tau = F.bit_count()
    alpha = max(size + (neither & (full ^ p)).bit_count()
                for size, both, neither in branch if not (both & p))
    d = 7 + m - len(ids) - 2*alpha
    assert d <= tau
    census[d, tau] += len(orbit)
    if d == tau and d in (2, 3):
        survive.append((p, d, len(orbit), F))
assert len(seen) == 32768
print("edge order:", edges, "simple cycles:", len(cycles))
print("labelled (d,tau) census:", sorted(census.items()))
print("surviving orbit counts:", Counter(d for p,d,z,F in survive), flush=True)

hist = Counter()
labelled = Counter()
best = {}
unresolved = []
for p, tau, z, F in survive:
    if monotonic()-start > 235:
        print("TIME GUARD before parity", p)
        break
    base = np.array([2-((p >> j) & 1) for j in range(m)], dtype=int)
    C = inc[[(p & mask).bit_count() % 2 == 1 for mask in cycles]]
    h = (7 - C @ base) // 2
    # L=base+2*x, k=2+t. Minimize sum(x)-tau*t subject to C*x-t >= h.
    A = np.column_stack((C, -np.ones(len(C), dtype=int)))
    obj = np.array([1]*m+[-tau], dtype=int)
    lp = linprog(obj, A_ub=-A, b_ub=-h, bounds=(0, None), method="highs")
    assert lp.success, (p, lp.message)
    y = [Fraction(float(v)).limit_denominator(100000) for v in -lp.ineqlin.marginals]
    nz = [(i, v) for i, v in enumerate(y) if v]
    den = lcm(*(v.denominator for _, v in nz))
    Y = [(i, int(v*den)) for i, v in nz]
    assert all(v >= 0 for _, v in Y) and sum(v for _, v in Y) >= tau*den
    assert all(sum(v for i,v in Y if C[i,j]) <= den for j in range(m))
    dual = Fraction(sum(int(h[i])*v for i,v in Y), den)
    offset = int(sum(base))-7*tau
    lower = offset + 2*ceil(dual)

    xt = np.array([ceil(v-1e-8) for v in lp.x[:-1]] + [floor(lp.x[-1]+1e-8)], dtype=int)
    assert np.all(xt >= 0) and np.all(A @ xt >= h)
    upper = offset + 2*int(obj @ xt)
    if lower != upper:
        ip = milp(obj, integrality=np.ones(m+1), bounds=Bounds(0, np.inf),
                  constraints=LinearConstraint(A, h, np.inf),
                  options={"time_limit": 2.0, "mip_rel_gap": 0.0})
        if ip.x is not None:
            v = np.rint(ip.x).astype(int)
            assert np.all(v >= 0) and np.all(A @ v >= h)
            if int(obj @ v) < int(obj @ xt): xt = v
        upper = offset + 2*int(obj @ xt)
    assert lower <= upper
    hist[tau, lower, upper] += 1
    labelled[tau, lower, upper] += z
    if lower != upper: unresolved.append(p)
    L = base + 2*xt[:-1]
    k = 2 + int(xt[-1])
    n = int(sum(L))-8
    alpha = (n-tau)//2
    g = int(min(C @ L))
    assert n-2*alpha == tau and g >= 2*k+3
    item = (upper, k, p, list(map(int,L)), bits(F), g, n, alpha, k*n-(2*k+1)*alpha)
    if tau not in best or item < best[tau]: best[tau] = item

print("processed orbits:", sum(hist.values()), "of", len(survive))
print("(tau, certified E lower, attained E upper): orbits / labelled")
for key, count in sorted(hist.items()): print(key, count, labelled[key])
print("unresolved parity masks:", unresolved[:100], "total", len(unresolved))
print("best (E,k,p,lengths,hitting-edge indices,odd girth,n,alpha,D):", best)
```
