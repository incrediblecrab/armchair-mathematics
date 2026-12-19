```python
from fractions import Fraction
import numpy as np
import sympy as sp

# Enumerate the twisted Weyl classes to check the three averaging weights.
I = np.eye(4, dtype=np.int64)
cartan = np.array([[2,-1,0,0], [-1,2,-1,0], [0,-2,2,-1], [0,0,-1,2]])
S = []
for i in range(4):
    s = I.copy()
    s[i] -= cartan[i]
    S.append(s)
D = np.fliplr(I) @ np.diag([2,2,1,1])
assert np.array_equal(D @ D, 2*I)
assert all(np.array_equal(D @ S[i], S[3-i] @ D) for i in range(4))

W = {I.tobytes(): I}
queue = [I]
while queue:
    w = queue.pop()
    for s in S:
        v = s @ w
        if v.tobytes() not in W:
            W[v.tobytes()] = v
            queue.append(v)
assert len(W) == 1152

t, u, z, k = sp.symbols("t u z k")
q = 2*t**2                     # t = 2^m
a = q**2-q+1
b = q**2+q+1
orders = [sp.expand(f) for f in (a, b-2*t*(q+1), b+2*t*(q+1))]
remaining = {(w @ D).tobytes(): w @ D for w in W.values()}
weights = [Fraction(0) for _ in orders]
while remaining:
    _, v = remaining.popitem()
    coeffs = sp.Matrix(v.tolist()).charpoly().all_coeffs()
    det = sum(c*t**i for i,c in enumerate(coeffs))  # det(I - t*v)
    queue = [v]
    size = 0
    while queue:
        h = queue.pop()
        size += 1
        for s in S:
            key = (s @ h @ s).tobytes()
            if key in remaining:
                queue.append(remaining.pop(key))
    for j,f in enumerate(orders):
        if det == f or det == -f:
            weights[j] += Fraction(size, len(W))
            print("torus order:", f, "twisted class size:", size, "weight:", weights[j])
assert weights == [Fraction(1,6), Fraction(1,12), Fraction(1,12)]

# Exact order obstructions for the line stabilizer.
A = z**2-z+1
P = z**4-z**2+1
assert sp.expand(orders[1]*orders[2] - P.subs(z,q)) == 0
print("a - (q^2-1):", sp.expand(A-(z**2-1)))
print("remainder of q^2-1 modulo q-2:", sp.rem(z**2-1,z-2,z))
print("a at q=3k-1:", sp.expand(A.subs(z,3*k-1)))
print("remainder of b_minus*b_plus modulo q^2-1:", sp.rem(P,z**2-1,z))

# Nonnegative coefficients after t = 2+u certify minima for every m >= 1.
mins = []
for f in orders:
    p = sp.Poly(f.subs(t,2+u),u)
    assert all(c >= 0 for c in p.all_coeffs())
    mins.append(int(p.eval(0)))
    print("order at t=2+u:", p.as_expr())
assert mins == [57,37,109]

def bound(ns):
    return sum(w*Fraction(n-e,n) for w,n,e in zip(weights,ns,[3,1,1]))

for m in (1,2,3):
    ns = [int(f.subs(t,2**m)) for f in orders]
    print("q:", 2**(2*m+1), "orders:", ns, "three-torus lower bound:", bound(ns))
coarse = bound([57,37,37])
print("uniform bound:", coarse, "margin over 89/325:", coarse-Fraction(89,325))
print("sharper uniform bound:", bound(mins), "limiting lower bound:", sum(weights))
```
