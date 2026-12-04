```python
from itertools import product
import sympy as sp

S = list(product(range(3), repeat=4))
index = {s: k for k, s in enumerate(S)}
arrows = {(1, 2), (1, 3), (1, 4), (2, 3), (3, 4), (4, 2)}
f = (-1, -16, -32, -48)

def payoff(i, s):
    pos = sum(s[j] > s[i] or (s[j] == s[i] and (j + 1, i + 1) in arrows)
              for j in range(4) if j != i)
    return f[pos]

entries, gains = {}, []
for k, s in enumerate(S):
    for i in range(4):
        for level in range(s[i] + 1, 3):
            t = s[:i] + (level,) + s[i + 1:]
            e = len(gains)
            entries[e, k] = -1
            entries[e, index[t]] = 1
            gains.append(payoff(i, t) - payoff(i, s))

D = sp.SparseMatrix(len(gains), len(S), entries)
u = sp.Matrix(gains)
trial = D * sp.Matrix([16 * sum(s) for s in S])
total, cross, trial_sq = u.dot(u), u.dot(trial), trial.dot(trial)
threshold = sp.Rational(3, 4) * total
print("edges, profiles:", D.shape)
print("||u||², <u,Dφ>, ||Dφ||²:", total, cross, trial_sq)
print("trial lower bound, (3/4)||u||²:", 2 * cross - trial_sq, threshold)
assert D.shape == (324, 81)
assert (total, cross, trial_sq) == (213244, 162912, 165888)

# The first column corresponds to (0,0,0,0); pin its potential to zero.
B = D[:, 1:]
x, _ = sp.Matrix(B.T * B).gauss_jordan_solve(sp.Matrix(B.T * u))
psi = sp.Matrix([0]).col_join(x)
p = D * psi
h = u - p
assert D.T * h == sp.zeros(len(S), 1)
pot, harm = p.dot(p), h.dot(h)
assert pot + harm == total
print("E_pot, E_harm:", pot, harm)
print("rho_pot (reduced):", pot / total)
print("rho_pot - 3/4:", (pot - threshold) / total)
```
