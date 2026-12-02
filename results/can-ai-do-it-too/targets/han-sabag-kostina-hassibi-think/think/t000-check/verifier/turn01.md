```python
import itertools
import sympy as s

q = s.Rational
B = s.diag(q(1, 10000), q(1, 5000))
H = s.diag(10000, 1)
P = s.diag(q(999999999999, 100000000), 39999)
G = s.Matrix([[1, 1], [q(1, 100), q(1, 50)]])

D = (s.eye(2) + H*P*H).inv()
F = B*G.T*G*B - G.T*D*G
J = s.Matrix(2, 2, lambda i, j: F[i,j] / (1 - B[i,i]*B[j,j]))
assert J == B*J*B - G.T*D*G + B*G.T*G*B
assert P.is_positive_semidefinite and J[0,0] > 0 and J.det() > 0
print("D =", D, "10^12 F =", 10**12 * F, "10^24 det(F) =", 10**24 * F.det())
print("J =", J, "det(J) =", J.det(), "dense trace =", P.trace())

# For sparse G, different rows give zero cross-block entries in J.
# Within each support, its nonzero gains act by invertible diagonal
# congruence, so setting them all to 1 preserves positive definiteness.
c = s.symbols("c", real=True)
cutoff = {}
for size in (1, 2):
    for S in itertools.combinations(range(2), size):
        K = s.Matrix([[(B[j,j]*B[k,k] - c)/(1 - B[j,j]*B[k,k])
                       for k in S] for j in S])
        minors = [s.factor(K[:r,:r].det()) for r in range(1, size+1)]
        region = s.reduce_inequalities(
            [c > 0, c <= 1] + [v > 0 for v in minors], c
        ).as_set()
        assert region == s.Interval.open(0, region.sup)
        cutoff[S] = region.sup
        print("columns", tuple(j+1 for j in S), "leading minors", minors,
              "admissible c =", region)

costs = []
for rows in itertools.product(range(2), repeat=2):
    cost = 0
    for i in range(2):
        S = tuple(j for j in range(2) if rows[j] == i)
        if S:
            # c = 1/(1+h_i^2*pi_i); an unused row needs no power.
            cost += (1/cutoff[S] - 1) / H[i,i]**2
    costs.append(cost)
    print("row per column", tuple(i+1 for i in rows), "trace infimum", cost)
print("sparse infimum =", min(costs), "gap above witness =", min(costs) - P.trace())
```
