```python
from fractions import Fraction as Q
from math import comb, floor

n, r = 65, 24

# Complete-graph vectors of positive mass p: choose the positive support,
# compose p there, then distribute negative mass p over the remaining sites.
def mass_layer(p):
    return sum(comb(n, j) * comb(p-1, j-1) * comb(p+n-j-1, p)
               for j in range(1, min(p, n-1)+1))

# Number of exterior vectors in Z^(n-2) with l1 norm <= m.
def ball(m):
    return sum(2**j * comb(n-2, j) * comb(m, j)
               for j in range(min(m, n-2)+1))

layers = [1] + [mass_layer(p) for p in range(1, 33)]
def H(k):
    # A violating pair has opposite signs. After fixing their order, the
    # exterior vector determines both endpoints from the mass p.
    loss = sum(ball(2*p-k-1) for p in range(k//2+1, k+1))
    return sum(layers[:k+1]) - 2*r*loss

values = [H(k) for k in range(33)]
nodes = [-(2*k+1)**2 for k in range(33)]
# F(x)=P(x^2), deg(P)=32, and P(nodes[k])=H(k) since i^64=1.
coef = list(map(Q, values))
for gap in range(1, 33):
    for j in range(32, gap-1, -1):
        coef[j] = (coef[j]-coef[j-1]) / (nodes[j]-nodes[j-gap])

# Evaluate Newton's interpolant at (1+u)^2 modulo u^3.
a, b, c = coef[32], Q(0), Q(0)
for j in reversed(range(32)):
    v = 1-nodes[j]
    a, b, c = coef[j]+v*a, v*b+2*a, v*c+2*b+a

# Independent check using the paper's two rotated recurrences.
def B(p):
    rows = [(1, 0, 0), (1, 1, 0)]
    for j in range(2, 65):
        h = Q(j-1, j)**p
        z, y, w = rows[-1]
        rows.append(tuple((1-h)*t-h*s
                          for t, s in zip((z, z+y, y+w), rows[-2])))
    return rows

A, C = B(2), B(1)
jet = tuple(v-12*(w+z) for v, w, z in zip(A[64], C[64], C[62]))
print("H(0), H(1), H(2), H(32):", *(values[k] for k in (0, 1, 2, 32)))
print("Independent jets agree:", jet == (a, b, c))
print("floor(4096*[a,b,c]):", [floor(4096*v) for v in (a, b, c)])
L = b*b-2*a*c
print("Exact Laguerre difference:", L)
print("floor(512*L):", floor(512*L))
```
