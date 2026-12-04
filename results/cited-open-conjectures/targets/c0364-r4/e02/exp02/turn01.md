```python
from itertools import accumulate, combinations_with_replacement
from collections import Counter
from math import comb
import sympy as S

def lr_points(t, m):
    lam = (t+3, 3, 2, 1, 0)
    nu = (2*t+3, t+3, 3, 2, 1)
    rows = tuple(m*(b-a) for a, b in zip(lam, nu))
    assert all(lam[i] >= nu[i+1] for i in range(4))  # disjoint columns
    prefix = (0, *accumulate(rows))
    target = m*(t+2)
    assert prefix[-1] - target == m*(t+1)

    def visit(i, ones, path):
        if i == len(rows):
            assert ones == target
            yield path[1:4]
            return
        # The twos in this row are read before its ones.
        balance = 2*ones - prefix[i]
        lo = max(0, rows[i]-balance, target-ones-(prefix[-1]-prefix[i+1]))
        hi = min(rows[i], target-ones)
        for k in range(lo, hi+1):
            yield from visit(i+1, ones+k, path+(ones+k,))
    return set(visit(0, 0, ()))

def H(m):
    return comb(2*m+3, 3) - 4*comb(m+2, 3)

ts = (2, 3, 4, 8, 17, 100)
for t in ts:
    counts = [len(lr_points(t, m)) for m in range(1, 13)]
    assert counts == [H(m) for m in range(1, 13)]
print("t tested:", ts, "H(1)..H(12):", counts)

base = lr_points(2, 1)
double = lr_points(2, 2)
sums = {tuple(x+y for x, y in zip(a, b))
        for a, b in combinations_with_replacement(base, 2)}
assert sums <= double
print("t=2 base (X2,X3,X4):", sorted(base))
print("distinct pair sums:", len(sums), "doubled points not among sums:", sorted(double-sums))

t = S.symbols("t", integer=True, positive=True)
half = S.Rational(1, 2)
X = (0, t, t+half, t+half, t+3*half, t+2)
rows = (t, t, 1, 1, 1)
dX = [S.expand(b-a) for a, b in zip(X, X[1:])]
print("vertex row ones:", dX)
print("vertex row twos:", [S.expand(a-b) for a, b in zip(rows, dX)])
print("vertex ballot slacks:", [S.expand(a+b-c) for a, b, c in zip(X, X[1:], accumulate(rows))])
A = S.Matrix([[-1,1,0], [1,1,0], [0,-1,1]])
print("active determinant:", A.det(), "unique solution:", tuple(A.inv()*S.Matrix([0,2*t+1,1])))

def cg(spins):
    D = Counter({0: 1})
    for s in spins:
        E = Counter()
        for j, n in D.items():
            for k in range(abs(j-s), j+s+1, 2):
                E[k] += n
        D = E
    return D

minimal, first_increment = cg((1,1,1)), cg((2,2,1))
print("minimal and first-increment decompositions:", sorted(minimal.items()), sorted(first_increment.items()))
print("minimal/minimal and increment/minimal pairings:",
      sum(n*n for n in minimal.values()), sum(n*first_increment[j] for j,n in minimal.items()))
m = S.symbols("M")
print("all-scale count factored:", S.factor(S.expand_func(S.binomial(2*m+3,3)-4*S.binomial(m+2,3))))
```
