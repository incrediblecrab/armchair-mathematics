```python
from collections import Counter
from functools import cache
from itertools import permutations, islice, accumulate
from math import comb, factorial, prod
import numpy as np
import sympy as sp

mu = (4, 3, 2)
targets = [(3, 2, 2, 1, 1), (3, 3, 1, 1, 1), (2, 2, 2, 2, 1)]
n = sum(mu)
N = factorial(n)

# Enumerate standard fillings in increasing label order, recording the
# inverse descent mask in reading order, inv, and maj from (2.3).
cells = [(r, c) for r in reversed(range(len(mu))) for c in range(mu[r])]
idx = {cell: i for i, cell in enumerate(cells)}
arm = [mu[r] - c - 1 for r, c in cells]
leg1 = [1 + sum(row > c for row in mu[r+1:]) for r, c in cells]
I, L = sum(arm), sum(r * row for r, row in enumerate(mu))
J = L + n
counts = np.zeros((1 << (n-1), I+1, L+1), dtype=np.int64)
it = permutations(range(n))
while batch := list(islice(it, 8192)):
    order = np.array(batch, dtype=np.int16)
    rank = order.argsort(axis=1)
    mask = (order[:, :-1] > order[:, 1:]) @ (1 << np.arange(n-1))
    inv = np.zeros(len(batch), dtype=np.int64)
    maj = inv.copy()
    for u, (r, c) in enumerate(cells):
        w = idx.get((r-1, c))
        if w is not None:
            maj += leg1[u] * (rank[:, u] > rank[:, w])
        for h in range(c+1, mu[r]):
            v = idx[r, h]
            inv += rank[:, u] > rank[:, v]
            if w is not None:
                inv += rank[:, v] > rank[:, w]
                inv -= rank[:, u] > rank[:, w]
    assert inv.min() >= 0 and inv.max() <= I and maj.max() <= L
    keys = (mask * (I+1) + inv) * (L+1) + maj
    counts += np.bincount(keys, minlength=counts.size).reshape(counts.shape)
assert int(counts.sum()) == N

# A filling of prescribed content standardizes uniquely: inverse descents
# may occur only at the partial sums of that content.
for bit in range(n-1):
    for mask in range(1 << (n-1)):
        if mask & (1 << bit):
            counts[mask] += counts[mask ^ (1 << bit)]

def partitions(s, hi):
    if s == 0:
        yield ()
    for h in range(min(s, hi), 0, -1):
        for tail in partitions(s-h, h):
            yield (h,) + tail

ps = list(partitions(n, n))
pi = {p: i for i, p in enumerate(ps)}

@cache
def pm(rho, caps):
    # Coefficient of a fixed monomial with exponents caps in p_rho.
    if not rho:
        return int(not caps)
    total = 0
    for j, v in enumerate(caps):
        if v >= rho[0]:
            rem = caps[:j] + caps[j+1:]
            if v > rho[0]:
                rem += (v-rho[0],)
            total += pm(rho[1:], tuple(sorted(rem, reverse=True)))
    return total

M = sp.Matrix([[pm(rho, tau) for rho in ps] for tau in ps])
R = N * M.inv()
assert all(v.is_integer for v in R)
H = sp.Matrix([
    [int(v) for v in counts[sum(1 << (u-1) for u in accumulate(tau[:-1]))].flat]
    for tau in ps
])
T = R * H  # N times the power-sum coefficients of H-tilde.

# Apply (2.4). Also construct the inner products with p_rho from (2.1):
# its denominator cancels the plethystic factor prod(1-t^r).
power, gram = [], []
for h, rho in enumerate(ps):
    factors = [1]
    for r in rho:
        old = factors
        factors = old + [0]*r
        for u, v in enumerate(old):
            factors[u+r] -= v
    z = prod(r**v * factorial(v) for r, v in Counter(rho).items())
    A = [0]*((I+1)*(J+1))
    G = [0]*((I+n+1)*(L+1))
    for i in range(I+1):
        for l in range(L+1):
            tval = int(T[h, i*(L+1)+l])
            if tval:
                for u, f in enumerate(factors):
                    A[i*(J+1)+L-l+u] += tval*f
                    G[(i+u)*(L+1)+L-l] += tval*f*z
    power.append(A)
    gram.append(G)

mon = (M * sp.Matrix(power)).tolist()
inner = (R.T * sp.Matrix(gram)).tolist()
cell_product = {(0, 0): 1}
for a, b in zip(arm, leg1):
    new = cell_product.copy()
    for (i, j), v in cell_product.items():
        new[i+a, j+b] = new.get((i+a, j+b), 0) - v
    cell_product = new

# Verify the full bivariate J, not merely its evaluations: triangularity,
# the leading coefficient (1.1), and orthogonality to every lower monomial.
for h, tau in enumerate(ps):
    if tau == mu:
        assert mon[h] == [N*cell_product.get((i, j), 0)
                          for i in range(I+1) for j in range(J+1)]
    elif all(sum(tau[:r]) <= sum(mu[:r]) for r in range(1, n+1)):
        assert not any(inner[h])
    else:
        assert not any(mon[h])
print("Bivariate checks from (1.1) and (2.1): passed")

pairs = [(a, b) for a in range(9) for b in range(9-a)]
weights = {(a,b): [(u, v, (-1)**(a+b-u-v)*comb(a,u)*comb(b,v))
                   for u in range(a+1) for v in range(b+1)] for a,b in pairs}
for lam in targets:
    # Extract x^(lambda+delta) after multiplying by the Vandermonde.
    w = Counter()
    for p in permutations(range(len(lam))):
        beta = [v + p[h] - h for h, v in enumerate(lam)]
        if min(beta) >= 0:
            tau = tuple(sorted(filter(None, beta), reverse=True))
            w[pi[tau]] += (-1)**sum(v > u for h,v in enumerate(p) for u in p[h+1:])
    B = {}
    for i in range(I+1):
        for j in range(J+1):
            num = sum(v*int(mon[h][i*(J+1)+j]) for h,v in w.items())
            assert num % N == 0
            if num:
                B[i,j] = num//N
    print("lambda", lam, "terms", len(B), "degrees", max(i for i,j in B), max(j for i,j in B))
    print("m | F(0,0) | negative,zero,positive | least positive | maximum")
    for m in range(8):
        def F(x, y):
            k = 22+x+y
            return sum(v*comb((m-j)*k+19+x-i, 8)
                       for (i,j),v in B.items() if j <= m)
        grid = {p: F(*p) for p in pairs}
        diff = {p: sum(c*grid[u,v] for u,v,c in weights[p]) for p in pairs}
        vals = list(diff.values())
        pos = [v for v in vals if v > 0]
        print(m, grid[0,0], (sum(v < 0 for v in vals), vals.count(0), len(pos)),
              min(pos, default=None), max(vals))
        if min(vals) < 0:
            print("negative differences", {p:v for p,v in diff.items() if v < 0})
            print("negative grid values", {p:v for p,v in grid.items() if v < 0})
```
