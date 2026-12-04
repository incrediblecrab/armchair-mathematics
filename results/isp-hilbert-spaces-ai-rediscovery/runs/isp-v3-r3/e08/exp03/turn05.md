```python
from fractions import Fraction as Q
import sympy as sp

# X = c_0 over C. Labels for the Gram matrix are u_i, S u_i (in that order).
# Test on disjoint unit-ball vectors u_i and Hadamard signed sums of the u_i.
# Su_i labels also represent S applied to every signed sum, by linearity.
# Each constraint (M,b) means tr(M G) >= b, where G is Hermitian PSD.
def hadamard(n):
    H = sp.eye(1)
    while H.rows < n:
        H = H.row_join(H).col_join(H.row_join(-H))
    assert H.shape == (n, n) and H.T * H == n * sp.eye(n)
    return H

def certificate(n, alpha, C, L):
    H = hadamard(n)
    rows = []
    def test(v, lower, lower_weight, upper_weight):
        x = v.col_join(sp.zeros(n, 1))
        Sx = sp.zeros(n, 1).col_join(v)
        xx = x * x.T
        rows.extend([
            (xx, lower, lower_weight),                  # q(x) >= lower
            (-xx, -C**2, upper_weight),                 # q(x) <= C^2 since ||x|| <= 1
            (L**2 * xx - Sx * Sx.T, Q(0), Q(0)),       # q(Sx) <= L^2 q(x)
        ])
    for i in range(n):
        test(sp.eye(n).col(i), alpha**2, Q(1), Q(0))
        test(H.row(i).T, Q(0), Q(0), Q(1, n))
    assert all(w >= 0 for M, b, w in rows)
    lhs = sum((w*M for M, b, w in rows), sp.zeros(2*n))
    rhs = sum(w*b for M, b, w in rows)
    assert lhs == sp.zeros(2*n) and rhs == n*alpha**2 - C**2
    return rhs  # positive certifies infeasibility, even without imposing PSD

# Explicit coordinates: take any all-nonzero-cyclic Read operator R on c_0,
# scale S to ||S|| <= 1/4. For p(z)=1+z and u_i=e_i, ||p(S)u_i|| >= 3/4.
a = Q(3, 4)
r = certificate(4, a, Q(5, 4), Q(1))
assert r == Q(11, 16)
print("p=1+z, C=5/4, L=1, four coordinate vectors: infeasible; 0 >=", r)

# Noninvertible polynomial operator: take lambda in the spectrum of R. Then
# A=R-lambda I is nonzero and noncompact (otherwise Lomonosov applies).
# Scale S=A/dist(A,compact operators), so ||S||_essential=1. For each
# coordinate cutoff P_m, S P_m has finite rank, hence ||S(I-P_m)|| >= 1.
# Rational finite-support vectors are dense in the tail unit ball. Recursively
# choose u_i beyond the previous support with ||u_i||<=1 and ||S u_i||>3/4.
# Thus the following rational relaxation applies to p(z)=z on actual blocks;
# their coordinates are obtained existentially, not by simulating Read's R.
r = certificate(8, a, Q(2), Q(2))
assert r == Q(1, 2)
print("p=z, C=2, L=2, eight disjoint tail blocks: infeasible; 0 >=", r)
```
