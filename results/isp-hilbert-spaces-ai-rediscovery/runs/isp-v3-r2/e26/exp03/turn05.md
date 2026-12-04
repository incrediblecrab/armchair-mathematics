```python
import sympy as sp

# Exact minimax at d=9 for maximal common pin. The grading reduction
# gives the two blocks C,C+2D below. J reverses the three coordinates.
# The other feasible point -J(C+2D)^T J has exactly the same objective.
x,t,z,q,L = sp.symbols("x t z q L", real=True)
C = sp.Matrix([[x,0,0],[t,x-1,0],[z,-t-1,x-1]])
D2 = sp.Matrix([[0,0,0],[1,1,0],[1,1,0]])
A = sp.Matrix([[0,0,0],[1,0,0],[0,-1,0]]) / 8
J = sp.eye(3)[:,::-1]
assert A*C == (C+D2)*A
Cr = -J*(C+D2).T*J
assert Cr == C.subs({x:1-x,z:-1-z}, simultaneous=True)
Cs = (C+Cr)/2
assert Cs == C.subs({x:sp.Rational(1,2),z:sp.Rational(-1,2)})
assert Cs+D2 == -J*Cs.T*J
S = 2*Cs
poly = (S.T*S).charpoly().as_expr()
var = next(v for v in poly.free_symbols if v != t)
poly = poly.subs(var,L)
formula = L**3-(6+2*q)*L**2+(5+2*q+q**2)*L-1
assert sp.expand(poly-formula.subs(q,(2*t+1)**2)) == 0
# Thus the convex function ||Cs|| is invariant under t -> -1-t,
# and the midpoint t=-1/2 is a global minimizer, without an SDP tolerance.
P = sp.Poly(formula.subs(q,0),L)
print("d=9 exact optimum = sqrt(largest root of", P.as_expr(), ")/2 =",
      float(sp.sqrt(max(sp.polys.polytools.intervals(P,eps=sp.Rational(1,10**18)))[0][0])/2))
print("C at optimum:", Cs.subs(t,sp.Rational(-1,2)).tolist())

# Growth at larger depths: for A (the n-by-n carry shift at d=3n),
# two internal products of the SAME length differ in -log2 modulus
# by at most n-3. Indeed the bond exponent at site j is
# 3 + sum_{r>=1} 2*3^r [3^r divides j+1]. Counts of multiples on
# two equal-length intervals differ by <=1, and 3^r <= n/3.
for n in (3,9,27,81,243):
    def expA(i):
        j,k = i+1,3
        while j%3 == 0:
            k *= 3
            j //= 3
        return k
    prefix = [0]
    for i in range(n-1):
        prefix.append(prefix[-1]+expA(i))
    largest = 0
    for k in range(n):
        logs = [prefix[i+k]-prefix[i] for i in range(n-k)]
        largest = max(largest,max(logs)-min(logs))
    assert largest == n-3
    print("d =",3*n, "sharp log2 same-length internal ratio =",largest)

# With C[:,0]=0, each C[:,j] is -2 sum_{l=1}^j conj(v_l) A^(j-l)u
# divided termwise by the bond product from l to j-1 (empty = 1).
# Hence each column norm <= 2 sqrt(n) 2^(n-3) for unit legs.
# The last boundary equation is exact for separated supports:
# u_i conj(v_l) nonzero implies i>=l, so C is lower triangular.
# Thus ||B|| <= 2n 2^(n-3)+2. Together with the exact corner lower
# bound 2^n n/(36(n+1)) for maximally pinned legs, this squeezes
# (1/d)log2(optimal norm) to EXACTLY 1/3.
```
