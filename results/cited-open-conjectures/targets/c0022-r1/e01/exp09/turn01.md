```python
from collections import Counter, deque
from fractions import Fraction as F
from math import comb
import sympy as sp

# Build ordinary KG(2d+1,d). Each neighbor is the complement minus one point.
# Permutations act transitively, so one root suffices to check the layer counts.
for d in range(1, 8):
    full, root = (1 << (2*d+1)) - 1, (1 << d) - 1
    def neighbors(x):
        comp = bits = full ^ x
        while bits:
            bit = bits & -bits
            yield comp ^ bit
            bits -= bit
    dist, todo = {root: 0}, deque([root])
    while todo:
        x = todo.popleft()
        for y in neighbors(x):
            if y not in dist:
                dist[y] = dist[x] + 1
                todo.append(y)
    assert len(dist) == comb(2*d+1, d) and max(dist.values()) == d
    Q = sp.zeros(d+1)
    for x, i in dist.items():
        counts = Counter(dist[y] for y in neighbors(x))
        c = (i+1)//2
        b = d+1-c if i < d else 0
        assert (counts[i-1], counts[i], counts[i+1]) == (c, d+1-c-b, b)
        for j, n in counts.items():
            Q[i, j] = n
    spectrum = sorted(Q.eigenvals(), reverse=True)
    assert spectrum[1] == (d-1 if d >= 2 else -1)
print("Actual graphs: diameter, intersection counts and theta_1 verified for d=1..7")

for d in range(2, 129):
    k, theta = d+1, d-1
    u = [F(1), F(theta, k)]
    for i in range(1, d):
        c = (i+1)//2
        u.append((theta*u[i] - c*u[i-1]) / (k-c))
    c = (d+1)//2
    assert theta*u[d] == c*u[d-1] + (k-c)*u[d]
    S = [(1-v)/(1-u[1]) for v in u]
    delta = [S[i+1]-S[i] for i in range(d)]
    assert delta == [1-F(2*(i//2), d-i%2) for i in range(d)]
    R = [F(i*i)/S[i] for i in range(1, d+1)]
    assert all(x < y for x, y in zip(R, R[1:]))
    if d in (5, 6):
        print(f"d={d}, admissible (i, S_i, R_i):",
              [(i, str(S[i]), str(R[i-1])) for i in range(d//2+1, d+1)])
print("Exact recurrence: R_1 < ... < R_d for d=2..128")

# Verify closed forms symbolically, including the terminal row where b_d=0.
D, s = sp.symbols("D s", integer=True)
k = D+1
odd = 1-2*s/D                  # Delta_(2s+1)
even = 1-2*s/(D-1)             # Delta_(2s+2)
Se = 2*s-s*(s-1)*(1/D+1/(D-1))
So = Se+odd
def residual(S, c, b, prev, nxt):
    return sp.factor(b*nxt-c*prev+2*S-k)
res = [
    Se.subs(s, s+1)-So-even,
    residual(Se, s, k-s, even.subs(s, s-1), odd),
    residual(So, s+1, k-s-1, odd, even),
    residual(Se, s, 0, even.subs(s, s-1), 0).subs(D, 2*s),
    residual(So, s+1, 0, odd, 0).subs(D, 2*s+1),
]
res = [sp.factor(v) for v in res]
assert res == [0]*5
print("Symbolic increment, two interior and two terminal residuals:", res)
print("Consecutive increment gaps:", sp.factor(odd-even),
      sp.factor(even-odd.subs(s, s+1)))
print("Terminal increments (even d, odd d):",
      sp.factor(even.subs(s, D/2-1)), sp.factor(odd.subs(s, (D-1)/2)))
print("R_d (even d, odd d):", sp.factor(D**2/Se.subs(s, D/2)),
      sp.factor(D**2/So.subs(s, (D-1)/2)))
```
