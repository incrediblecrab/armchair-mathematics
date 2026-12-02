```python
import itertools as it
import sympy as s

cells = list(it.product(range(4), repeat=2))
diag = [(i, i) for i in range(4)]
off = [v for v in cells if v not in diag]
order = diag + off

def edge(u, v):
    rook = u != v and (u[0] == v[0] or u[1] == v[1])
    return int(rook ^ ((u in diag) != (v in diag)))

A = s.Matrix([[edge(u, v) for v in order] for u in order])
def clique_count(k):
    return sum(all(edge(u, v) for u, v in it.combinations(S, 2))
               for S in it.combinations(order, k))

print("switched triangles, K4s:", clique_count(3), clique_count(4))

# Rotate the four equal-weight coordinates before treating the weights.
U = s.Matrix([[1,1,1,1], [1,1,-1,-1], [1,-1,1,-1], [1,-1,-1,1]]) / 2
assert U*U.T == s.eye(4)
T = s.diag(U, s.eye(12))
B = T*A*T.T
color = [i ^ j for i, j in off]
assert all(B[0, 4+j] == 1 for j in range(12))
assert all([a for a in range(1,4) if B[a,4+j]] == [color[j]]
           and abs(B[color[j],4+j]) == 1 for j in range(12))
# After deleting coordinate 0, assign each rotated coordinate a color
# different from the one it sees. The remainder is signed tripartite.
part = [2,3,1] + color
assert all(B[i+1,j+1] == 0 for i in range(15) for j in range(15)
           if part[i] == part[j])
print("exact zero diagonal blocks after deletion:", [part.count(i) for i in (1,2,3)])

w = s.symbols("w0:12", positive=True)
d = s.symbols("d", positive=True)
t = sum(w)
h = t + 4*d
v = s.Matrix(w)
F = (v.T*A[4:,4:]*v)[0]
masses = [sum(w[i] for i in range(12) if color[i] == c) for c in (1,2,3)]
missing = sum(w[i]*w[j] for i,j in it.combinations(range(12),2)
              if color[i] != color[j] and not A[4+i,4+j])
sos = 2*sum((x-y)**2 for x,y in it.combinations(masses,2)) + 12*missing

# P(H) <= (2/3)||H||_F^2 for signed tripartite H (PSD pinching).
# Restoring the deleted coordinate costs at most its two squared cross rows.
weights = [d]*4 + list(w)
rest_frob2 = sum(B[i,j]**2*weights[i]*weights[j]
                 for i in range(1,16) for j in range(1,16))
restore_cost = 2*sum(B[0,j]**2*d*weights[j] for j in range(1,16))
upper = s.Rational(2,3)*rest_frob2 + restore_cost
assert s.expand(rest_frob2-F-2*d*t) == s.expand(restore_cost-2*d*t) == 0
assert s.expand(4*h**2-9*upper-sos-2*d*t-64*d**2) == 0
print("certified 4h^2 - 9P(Q) >=", "64d^2 + 2dt + 2 sum_{a<b}(mass_a-mass_b)^2 + 12 sum_missing w_i w_j")

# For a join use a PSD correction with block-constant component
# diag(J_h/3, J_p, ..., J_p) - J_n/(r+3). Outside the core the
# corrected entries are exactly 1-1/(r+3). Check the residual bound.
r, H, g = s.symbols("r H g", positive=True)
k = r+3
c = s.Rational(1,3)-1/k
q = 1-1/k
D0 = g**2-(2*H/3)**2
join_upper = (g+c*H)**2-(q*H)**2
assert s.factor(join_upper-D0-2*c*H*(g-2*H/3)) == 0
print("join bound: D_r <= D_0 + 2r h (sqrt(P(Q))-2h/3)/(3(r+3))")

# Direct independent check on the three-heavy-cell path, with all weights
# scaled by 3. Use only exact characteristic polynomials and rational intervals.
for L, r0 in [(1,0), (10,0), (1000,0), (1000,1), (1000,100)]:
    weights = [3*(L if i == 0 and j != 0 else 1) for i,j in order]
    h0 = sum(weights)
    p = h0//3
    M = A*s.diag(*weights)
    if r0:
        M = M.row_join(s.ones(16,1)*r0*p).col_join(
            s.Matrix([weights+[(r0-1)*p]]))
    lo = hi = -((r0+2)*p)**2
    for (a,b), mult in M.charpoly().as_poly().intervals(eps=s.Rational(1,10**9)):
        lo += mult*max(0,a)**2
        hi += mult*max(0,b)**2
    print("L,r =", L, r0, " exact excess in", (s.floor(lo),s.ceiling(hi)))
```
