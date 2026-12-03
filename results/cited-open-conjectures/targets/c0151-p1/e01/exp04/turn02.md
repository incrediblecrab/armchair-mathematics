```python
from itertools import combinations
import sympy as s

q = s.Rational
cells = list(range(16))
diag = [0, 5, 10, 15]
off = [i for i in cells if i not in diag]
color = {i: (i % 4 - i // 4) % 4 for i in cells}
R = s.Matrix(16, 16, lambda i,j: int(i != j and (i//4 == j//4 or i%4 == j%4)))
T = [t for t in combinations(off,3) if all(R[i,j] for i,j in combinations(t,2))]
assert len(T) == 8
assert all(color[i] != color[j] for i,j in combinations(cells,2) if R[i,j])
assert all(any(i in t for t in T) for i in off)
assert all(any(i in t and j in t for t in T) for i,j in combinations(off,2) if R[i,j])
outside_degree = max(sum(R[i,j] for j in t) for t in T for i in off if i not in t)
assert outside_degree == 1
assert all(not all(R[i,j] for i,j in combinations(v,2)) for v in combinations(off,4))

# Transferring mass between nonadjacent cells has zero quadratic coefficient.
# Choose the nondecreasing direction and exhaust one cell. Repetition ends in
# a clique, hence inside a triangle. Starting below the 5/6 cap, this path
# crosses a triangle of mass exactly 5/6 before reaching that clique.
directions = [s.eye(16)[:,i] - s.eye(16)[:,j]
              for i,j in combinations(off,2) if not R[i,j]]
assert all((v.T*R*v)[0] == 0 for v in directions)
print("merge directions, endpoint triangles, maximum outside degree:",
      len(directions), len(T), outside_degree)

# At the crossing, a,b,c are the triangle weights, a the largest, u the
# outside mass. The outside is 3-colorable, so its ordered edge mass is at
# most 2u²/3. Each outside vertex sees at most one triangle vertex.
a,b,c,u = s.symbols("a b c u", real=True)
t = a+b+c
edge_upper = t**2 - (a*a+b*b+c*c) + 2*u*a + q(2,3)*u**2
cap = t**2 - (t-u)**2/3 + q(5,3)*u**2
sos = ((a-u-b)**2 + (a-u-c)**2 + (b-c)**2)/3
assert s.expand(cap - edge_upper - sos) == 0
w,d,h = s.symbols("w d h", positive=True)
crossing_bound = s.expand((s.Symbol("t")**2 - (s.Symbol("t")-u)**2/3
                           + q(5,3)*u**2).subs({s.Symbol("t"):5*w/6, u:w/6}))
assert crossing_bound == q(16,27)*w**2
# The full unswitched blow-up is 4-colorable, so Ando-Lin gives
# s+ <= 3 tr(A²)/4. The diagonal/off-diagonal contribution to tr(A²) is 4dw.
target = q(4,9)*(w+4*d)**2
print("low-concentration ordered off-edge cap:", crossing_bound)
print("low-concentration certified margin:",
      s.factor(target - q(3,4)*(crossing_bound + 4*d*w)))

# Verify the other certificate for every possible heavy triangle.
for anchor in T:
    V = s.zeros(16,3)
    for i in off:
        for j in range(3):
            V[i,j] = int(color[i] == 1+j) - q(1,3)
    row = len({i//4 for i in anchor}) == 1
    for i in anchor:
        k = i%4 if row else i//4
        V[5*k,:] = -V[i,:]
    F = R + V*V.T
    z = {i:sum(F[i,j]**2 for j in diag) for i in off}
    assert max(F[i,j]**2 for i in off for j in off) == q(4,9)
    assert all(z[i] == q(4,3) for i in anchor)
    assert max(z[i] for i in off if i not in anchor) == 4
    assert sum(F[i,j]**2 for i in diag for j in diag) == 2

# h denotes triangle mass above 5w/6. Distance of the weighted adjacency
# matrix to the negative semidefinite cone is sqrt(s+); -sqrt(D)VV' sqrt(D)
# is a feasible point. The entrywise bounds above bound its squared distance.
mass = 5*w/6+h
dist_upper = q(4,9)*w**2 + 2*d*(q(4,3)*mass + 4*(w-mass)) + 2*d**2
print("high-concentration certified margin:", s.factor(target - dist_upper))

# The three heavy off-diagonal cells induce K_{k,k,k} after switching.
k = s.symbols("k", positive=True)
print("heavy-row lower bound on s+/n² and its limit:",
      (2*k)**2/(3*k+13)**2, s.limit((2*k)**2/(3*k+13)**2,k,s.oo))
```
