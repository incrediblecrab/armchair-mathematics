```python
import itertools as it
import sympy as sp

V = [(i, i) for i in range(4)] + [(i, j) for i in range(4) for j in range(4) if i != j]
R = sp.Matrix(16, 16, lambda i, j: int(i != j and
              (V[i][0] == V[j][0] or V[i][1] == V[j][1])))
A = R.copy()
for i in range(4):
    for j in range(4, 16):
        A[i, j] = A[j, i] = 1 - R[i, j]
switch = sp.diag(sp.ones(4)/2 - sp.eye(4), sp.eye(12))
assert switch * R * switch == A
def cliques(k):
    return sum(all(A[i, j] for i, j in it.combinations(C, 2))
               for C in it.combinations(range(16), k))
print("Switched base: triangles, K4s =", cliques(3), cliques(4))

x = sp.Symbol("x")
def root_bounds(triple):
    weights = [1]*4 + list(triple) + [1]*9
    p = sp.Poly((R * sp.diag(*weights)).charpoly(x).as_expr(), x)
    roots = p.intervals(eps=sp.Rational(1, 10**8))
    assert all(b < 0 or a > 0 for (a, b), m in roots)
    pos = [(a, b, m) for (a, b), m in roots if a > 0]
    assert sum(m for a, b, m in pos) == 7
    scale = sp.Rational(10**6, sum(weights)**2)
    return (sp.floor(scale * sum(m*a*a for a, b, m in pos)),
            sp.ceiling(scale * sum(m*b*b for a, b, m in pos)))
grid = {t: root_bounds(t) for t in it.combinations_with_replacement([8, 32, 128], 3)}
print("Independent heavy-row grid {8,32,128}^3 up to permutation;",
      "largest certified upper bound on 10^6 s+/n^2:",
      max((hi, t) for t, (lo, hi) in grid.items()))
for t in [(1, 1, 1), (8, 32, 128), (100, 101, 102), (1000, 1001, 1002)]:
    print(t, "certified interval for 10^6 s+/n^2 =", grid[t] if t in grid else root_bounds(t))

# Exact certificate for arbitrary weights: rotate just the four equal-size diagonal cells.
H = sp.Matrix([[1, 1, 1, 1], [1, 1, -1, -1],
               [1, -1, 1, -1], [1, -1, -1, 1]])/2
Q = sp.diag(H, sp.eye(12))
assert Q.T*Q == sp.eye(16)
B = Q.T*A*Q
off = list(range(4, 16))
groups = [[j for j in off if B[k, j] != 0] for k in (1, 2, 3)]
assert sorted(sum(groups, [])) == off and all(len(g) == 4 for g in groups)
assert all(B[0, j] == 1 for j in off)
colors = [g + [1+(k+1)%3] for k, g in enumerate(groups)]
assert sorted(sum(colors, [])) == list(range(1, 16))
assert all(B[i, j] == 0 for c in colors for i in c for j in c)
print("After deleting the constant diagonal direction, zero diagonal blocks:",
      [[V[j] for j in g] for g in groups], "with cyclically reassigned contrast directions")

d = sp.Symbol("d", positive=True)
w = (d,)*4 + sp.symbols("w0:12", positive=True)
S = sum(w[4:])
def tr_square(indices):
    return 2*sum(B[i, j]**2*w[i]*w[j] for i, j in it.combinations(indices, 2))
full, compressed, off_only = map(tr_square, [range(16), range(1, 16), off])
assert sp.expand(full - compressed - 2*d*S) == 0
assert sp.expand(compressed - off_only - 2*d*S) == 0

# Interlacing bounds the increase in s+ by the increase in trace-square.
# For the three-block compression, s+ <= (2/3) trace-square.
upper = full - compressed + sp.Rational(2, 3)*compressed
mass = [sum(w[j] for j in g) for g in groups]
missing = sum(w[i]*w[j] for g, h in it.combinations(groups, 2)
              for i in g for j in h if not B[i, j])
slack = (64*d*d + 2*d*S + 2*sum((a-b)**2 for a, b in it.combinations(mass, 2))
         + 12*missing)
assert sp.expand(4*(S+4*d)**2 - 9*upper - slack) == 0
print("Verified symbolic lower bound on 4 n^2 - 9 s+:",
      "64 d^2 + 2 d S + 2 sum_{k<l}(mass[k]-mass[l])^2 + 12 sum_missing w_i w_j")

Wlim = sp.diag(*([0]*4 + [1]*3 + [0]*9))
print("Limit charpoly after dividing by t for heavy row (t,t+1,t+2):",
      sp.factor((A*Wlim).charpoly(x).as_expr()))
```
