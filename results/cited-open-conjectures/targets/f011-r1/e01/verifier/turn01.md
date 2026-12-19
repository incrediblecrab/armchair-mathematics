```python
from itertools import product
from math import comb, lcm
import sympy as s

t = s.symbols("t")
w = [1]*30 + [2, 8]
n, W, D = len(w), sum(w), lcm(*w)

# Eliminate e_1 using w_1=1; express the cube in an integral basis of N.
Q = (-s.Matrix(w[1:])).row_join(s.eye(n-1))
B = s.Matrix([[1,0,0], [1,2,0], [1,0,2]])
E = B.inv() * s.Matrix(list(product((-1,1), repeat=3))).T
R = B.inv() * s.diag(-1,1,1) * B
V = s.diag(E, Q)
G = s.diag(R, s.eye(n-1))
cols = lambda A: {tuple(A[:,j]) for j in range(A.cols)}
assert all(x.is_integer for x in V) and all(x.is_integer for x in G)
assert G*G == s.eye(V.rows) and cols(G*V) == cols(V)
mass = s.Matrix([s.Rational(1, 2*E.cols)]*E.cols +
                [s.Rational(x, 2*W) for x in w])
assert min(mass) > 0 and sum(mass) == 1 and V*mass == s.zeros(V.rows,1)
assert V.rank() == V.rows
print("dimension, fixed interior origin:", V.rows, True)

# Each quotient point has a unique integer lift a with 0 <= min(a_j/w_j) < 1.
# If that minimum is k/D, the least dilation of Q containing it is
# sum(a)-W*k/D. Count lifts with minimum exactly k/D by subtracting
# two translated nonnegative orthants.
assert W % D == 0
L = [sum((k*x+D-1)//D for x in w) for k in range(D+1)]
shifts = [(L[k]-W*k//D, L[k+1]-W*k//D) for k in range(D)]
S = sum(t**a-t**b for a,b in shifts)
# F_Q = S/(1-t)^(n+1): n orthant coordinates and one dilation slack.
H = s.Poly(s.cancel(S/(1-t)), t)
print("orthant shifts:", shifts, "H(-1):", H.eval(-1))

def qcount(m):
    def orthant(a):
        return comb(n+m-a, n) if m >= a else 0
    return sum(orthant(a)-orthant(b) for a,b in shifts)

def cube(m, reflection):
    return sum(1 for x,y,z in product(range(-m,m+1), repeat=3)
               if (x-y)%2 == (y-z)%2 == 0 and (not reflection or x == 0))

for g,A in [(0,s.eye(3)), (1,R)]:
    e = [cube(m,g) for m in range(14)]
    # Each parity subsequence has degree <= 3 by Ehrhart's theorem:
    # twice either fixed cube section has vertices in N.
    F = 0
    for b in (0,1):
        a = e[b:b+8:2]
        for j in range(4):
            F += a[0]*t**(b+2*j)/(1-t**2)**(j+1)
            a = [y-x for x,y in zip(a,a[1:])]
    det = (s.eye(3)-t*A).det()
    # Cube shells have integral radius r; the remaining fiber is (m-r)Q.
    factor = s.factor((1-t)*F*det)
    phi = s.cancel(factor*H.as_expr())
    print("g, cube factor, residual denominator:", g, factor, s.denom(phi))

    # Independently extract degree 13 from raw fixed-point counts on mP.
    shell = [e[0]] + [y-x for x,y in zip(e,e[1:])]
    counts = [sum(shell[r]*qcount(m-r) for r in range(m+1)) for m in range(14)]
    determinant = s.Poly((1-t)**n*det, t)
    value = sum(determinant.nth(j)*counts[13-j] for j in range(14))
    print("chi_13P, phi_13:", counts[13], value)
    if s.denom(phi) == 1:
        poly = s.Poly(phi,t)
        assert poly.nth(13) == value
        print("character polynomial degree:", poly.degree())
```
