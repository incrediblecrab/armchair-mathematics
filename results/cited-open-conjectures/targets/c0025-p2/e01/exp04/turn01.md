```python
from collections import Counter
from fractions import Fraction
from math import gcd
import sympy as s

# Simple-root basis of F4, with the two long simple roots first.
C = s.Matrix([[2,-1,0,0], [-1,2,-1,0], [0,-2,2,-1], [0,0,-1,2]])
I = s.ImmutableMatrix(s.eye(4))
generators = []
for i in range(4):
    R = s.eye(4)
    R[i, :] = R[i, :] - C[i, :]
    generators.append(s.ImmutableMatrix(R))

W, stack = {I}, [I]
while stack:
    w = stack.pop()
    for r in generators:
        v = w*r
        if v not in W:
            W.add(v)
            stack.append(v)

# The Ree endomorphism on the lattice is t*D, with t=2^m, q=2*t^2.
D = s.ImmutableMatrix(4, 4, lambda i,j: (2,2,1,1)[j] if i+j == 3 else 0)
assert D*D == 2*I
assert all(D*r == generators[3-i]*D for i,r in enumerate(generators))

# charpoly coefficients in descending order are det(I-t*w*D)
# coefficients in ascending order. Normalize the sign for the torus order.
hist = Counter()
for w in W:
    c = (w*D).charpoly().all_coeffs()
    sign = s.sign(c[-1])
    hist[tuple(sign*a for a in c)] += 1

t, Q, k = s.symbols("t Q k")
q = 2*t**2
orders = [q**2-q+1, q**2+q+1-2*t*(q+1), q**2+q+1+2*t*(q+1)]
counts = [hist[tuple(s.Poly(f,t).nth(i) for i in range(5))] for f in orders]
weights = [Fraction(n,len(W)) for n in counts]
print("Weyl group order; multiplicities A,B-,B+; weights:", len(W), counts, weights)
assert len(W) == 1152 and counts == [192,96,96]

G = Q**12*(Q**6+1)*(Q**4-1)*(Q**3+1)*(Q-1)
lines = (Q**2+1)*(1+Q**3+Q**6+Q**9)
H = Q**12*(Q**2-1)*(Q-1)
assert s.expand(G-lines*H) == 0
A, P = Q**2-Q+1, Q**4-Q**2+1
assert s.expand(orders[1]*orders[2]-P.subs(Q,q)) == 0
print("B product residues mod Q and Q^2-1:", [s.rem(P,d,Q) for d in (Q,Q**2-1)])
print("A residues mod Q, Q-1, Q+1:", [s.rem(A,d,Q) for d in (Q,Q-1,Q+1)])
print("A at Q=3k-1:", s.expand(A.subs(Q,3*k-1)))

# Positive nonconstant coefficients after shifting t by 2 certify that
# each order increases on t>=2, so the exact three-term bound does too.
for f in orders:
    p = s.Poly(f.subs(t,t+2),t)
    print("order at t+2:", p.as_expr())
    assert all(c > 0 for c in p.all_coeffs())

for m in (1,2,3):
    T = 2**m
    Q0 = 2*T*T
    ns = [int(f.subs(t,T)) for f in orders]
    h = int(H.subs(Q,Q0))
    escaped = [gcd(n,h) for n in ns]
    assert escaped == [3,1,1]
    L = sum(w*Fraction(n-e,n) for w,n,e in zip(weights,ns,escaped))
    print("q, orders, three-term lower bound:", Q0, ns, L)
    if m == 1:
        print("minimum bound minus 89/325:", L-Fraction(89,325))
        print("certified derangements at q=8, at least:", L*int(G.subs(Q,Q0)))
print("6/19 minus 89/325:", Fraction(6,19)-Fraction(89,325))
```
