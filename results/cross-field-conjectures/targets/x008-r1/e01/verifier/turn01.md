```python
from itertools import product
import sympy as sp

N, K = 4, 3
arrows = [(1, 2), (1, 3), (1, 4), (2, 3), (3, 4), (4, 2)]
f = (-1, -16, -32, -48)
states = list(product(range(K), repeat=N))
index = {s: k for k, s in enumerate(states)}

def positions(s):
    r = [0] * N
    for a, b in arrows:
        a, b = a - 1, b - 1
        loser = b if s[a] >= s[b] else a
        r[loser] += 1
    return r

pay = [tuple(f[r] for r in positions(s)) for s in states]
edges = []
for k, s in enumerate(states):
    for i in range(N):
        for x in range(s[i] + 1, K):
            t = s[:i] + (x,) + s[i+1:]
            edges.append((k, index[t], i))

D = sp.zeros(len(edges), len(states))
u = sp.zeros(len(edges), 1)
for e, (a, b, i) in enumerate(edges):
    D[e, a], D[e, b] = -1, 1
    u[e] = pay[b][i] - pay[a][i]

# Dropping the all-zero profile's column fixes its potential to zero.
B = D[:, 1:]
psi = (B.T * B).inv(method="DM") * (B.T * u)
p = B * psi
h = u - p
assert D.T * h == sp.zeros(len(states), 1)

total, pot, harm = u.dot(u), p.dot(p), h.dot(h)
assert total == pot + harm
trial = D * sp.Matrix([16 * sum(s) for s in states])
bound = 2 * u.dot(trial) - trial.dot(trial)
threshold = sp.Rational(N - 1, N)
print("profiles, edges, all-tied positions:", len(states), len(edges), positions(states[0]))
print("total, <u,trial>, <trial,trial>:", total, u.dot(trial), trial.dot(trial))
print("trial lower bound, threshold energy, margin:", bound, threshold * total, bound - threshold * total)
print("potential energy, harmonic energy:", pot, harm)
print("potential share, excess over threshold:", pot / total, pot / total - threshold)
```
