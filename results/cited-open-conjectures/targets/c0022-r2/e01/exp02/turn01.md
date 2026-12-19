```python
from collections import deque
from fractions import Fraction as F
import sympy as s

# Permutations and complementation act transitively, so one root suffices.
for m in range(2, 8):
    d, k = 2*m + 1, m + 1
    full = (1 << d) - 1
    root = (1 << m) - 1

    def neighbors(x):
        bits = (full ^ x) if x.bit_count() == m else x
        while bits:
            bit = bits & -bits
            yield x ^ bit
            bits ^= bit

    dist = {root: 0}
    queue = deque([root])
    while queue:
        x = queue.popleft()
        for y in neighbors(x):
            if y not in dist:
                dist[y] = dist[x] + 1
                queue.append(y)
    assert len(dist) == 2*s.binomial(d, m) and max(dist.values()) == d

    rows = {}
    for x, i in dist.items():
        assert i == (x ^ root).bit_count()
        steps = [dist[y] - i for y in neighbors(x)]
        row = tuple(steps.count(j) for j in (-1, 0, 1))
        assert rows.setdefault(i, row) == row
    Q = s.zeros(d + 1)
    for i, (c, a, b) in rows.items():
        assert (c, a, b) == ((i+1)//2, 0, k-(i+1)//2)
        if i:
            Q[i, i-1] = c
        if i < d:
            Q[i, i+1] = b
    p = Q.charpoly()
    assert p.as_expr() == s.prod(p.gen**2-j*j for j in range(1, k+1)).expand()
    theta = k - 1

    u = [F(1)]
    for i in range(d):
        c, a, b = rows[i]
        u.append(((theta-a)*u[i] - (c*u[i-1] if i else 0))/b)
    assert theta*u[d] == rows[d][0]*u[d-1]
    R = {i: i*i*(1-u[1])/(1-u[i]) for i in range(1, d+1)}
    assert all(R[i] == F((d-1)*i*i, d*i-(i%2)) for i in R)
    ranking = sorted(R, key=R.get, reverse=True)
    print(f"m={m}, |X|={len(dist)}, theta1={theta}, top two (i,R_i):",
          [(i, str(R[i])) for i in ranking[:2]])
    if m == 2:
        print("  cosines:", ", ".join(map(str, u)))
        print("  scores: ", ", ".join(map(str, R.values())))

# Symbolic certificate for every m: verify both parity rows of (7)
# and both boundary rows, not just the sampled graphs.
m, r = s.symbols("m r", integer=True, positive=True)
k, d = m+1, 2*m+1
def even(r):
    return 1 - r*d/(m*k)
def odd(r):
    return even(r) - 1/k

residuals = [
    m*even(0) - k*odd(0),
    m*even(r) - r*odd(r-1) - (k-r)*odd(r),
    m*odd(r) - (r+1)*even(r) - (k-r-1)*even(r+1),
    m*odd(m) - k*even(m),
]
print("Symbolic recurrence residuals:", [s.factor(z) for z in residuals])
for i, ui, eps in [(2*r, even(r), 0), (2*r+1, odd(r), 1)]:
    score = i*i*(1-odd(0))/(1-ui)
    assert s.factor(score - (d-1)*i*i/(d*i-eps)) == 0

D, i, e = s.symbols("d i epsilon", positive=True)
R = (D-1)*i*i/(D*i-e)
Rd = s.factor(R.subs({i: D, e: 1}))
print("i - R_i =", s.factor(i-R))
print("R_d =", Rd, "; R_d - (d-1) =", s.factor(Rd-(D-1)))
```
