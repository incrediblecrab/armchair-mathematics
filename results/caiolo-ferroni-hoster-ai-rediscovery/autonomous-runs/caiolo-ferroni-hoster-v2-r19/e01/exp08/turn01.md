```python
from itertools import product
from math import comb
import numpy as np
import sympy as sp

# Axes 0,1 = A; 2,3 = B; 4,5 = C; 6,7 = D.
shape = (3,) * 8
profiles = np.array(list(product(range(3), repeat=8)), dtype=np.int16)
exceptional = {15, 51, 195, 60, 204}
vr = np.array([3 if I in exceptional else min(4, I.bit_count())
               for I in range(256)], dtype=np.int16)
outside = np.array([[1 - ((I >> i) & 1) for i in range(8)]
                    for I in range(256)], dtype=np.int16)
R = (profiles @ outside.T + 2 * vr).min(axis=1).reshape(shape)
flat = np.ones(shape, dtype=bool)
for axis in range(8):
    r = np.moveaxis(R, axis, 0)
    np.moveaxis(flat, axis, 0)[:2] &= r[1:] > r[:2]
layer = [flat & (R == k) for k in range(9)]
assert R[(2,)*8] == 8 and layer[8].sum() == 1
print("flat profiles by rank:", [int(q.sum()) for q in layer])

def upward(v, m, n):
    a = v.copy()
    for i, size in enumerate((m,)*4 + (n,)*4):
        b = np.moveaxis(a, i, 0)
        b[2] += b[1] + b[0]
        b[1] += size * b[0]
    return a

bottom = np.zeros(shape, dtype=np.int64)
bottom[(0,)*8] = 1

def gamma(m, n):
    f = [0]*128
    f[0] = 1
    def visit(mask, start, z):
        for k in range(start, 8):
            s = mask | (1 << (k-1))
            v = np.where(layer[k], z, 0)
            f[s] = int(v.sum())
            if k < 7:
                visit(s, k+1, upward(v, m, n))
    visit(0, 1, upward(bottom, m, n))
    h = f.copy()
    for i in range(7):
        for s in range(128):
            if s & (1 << i):
                h[s] -= h[s ^ (1 << i)]
    assert min(h) >= 0
    return tuple(sum(h[127 ^ s] for s in range(64)
                     if not (s & (s << 1)) and s.bit_count() == j)
                 for j in range(4))

# Independent incidence-algebra check: A_st=(-x)^d, B_st=(-1)^d.
# K=A^{-1}B, hence H*=C^{-1}A, C_st=(-1)^d(1+x+...+x^d).
def incidence(m, n, x):
    z = [upward(bottom, m, n)]
    for k in range(1, 9):
        val = sum(-(-1)**(k-j) * sum(x**i for i in range(k-j+1)) * z[j]
                  for j in range(k))
        z.append(upward(np.where(layer[k], val, 0), m, n))
    return sum(int(z[j][(2,)*8]) * (-x)**(8-j) for j in range(9))

grid = {(m,n): gamma(m,n) for m in range(2,7) for n in range(2,7)}
g22 = grid[2,2]
for x0 in (0, 1, 2, 3):
    assert incidence(2,2,x0) == sum(g*x0**j*(1+x0)**(7-2*j)
                                     for j,g in enumerate(g22))

# Interpolate directly in u=m-2, v=n-2.
u,v,t = sp.symbols("u v t")
Vinv = sp.Matrix([[i**j for j in range(5)] for i in range(5)]).inv()
G = []
for k in range(4):
    Y = sp.Matrix(5, 5, lambda i,j: grid[int(i)+2,int(j)+2][k])
    C = Vinv * Y * Vinv.T
    assert all(c.is_Integer for c in C)
    G.append(sp.Poly.from_dict({(i,j): C[i,j] for i,j in product(range(5),repeat=2)},
                               (u,v), domain=sp.ZZ))
    print("gamma", k, "shifted power coefficients, rows u^i:", C.tolist())
for m,n in [(7,3),(4,8)]:
    assert tuple(g.eval({u:m-2,v:n-2}) for g in G) == gamma(m,n)

d,c,b,a = G
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
co = D.coeffs()
print("discriminant bidegree, total degree, nonzero terms, negative terms, smallest nonzero coefficient:",
      D.degree_list(), D.total_degree(), len(co), sum(1 for z in co if z<0), min(co))
for p in [(2,2),(2,6),(6,2),(6,6),(2,100),(100,2)]:
    sub = {u:p[0]-2, v:p[1]-2}
    print("(m,n)", p, "gamma", tuple(g.eval(sub) for g in G), "D", D.eval(sub))

for name, U, W in [("diagonal",t,t), ("m=2",0,t), ("n=2",t,0),
                   ("m=5",3,t), ("n=5",t,3), ("n=2m",t,2*t+2),
                   ("m=2n",2*t+2,t)]:
    Z = sp.Poly(0,t,domain=sp.ZZ)
    P,Q = sp.Poly(U,t,domain=sp.ZZ),sp.Poly(W,t,domain=sp.ZZ)
    pp = [P**i for i in range(17)]
    qq = [Q**i for i in range(17)]
    for (i,j),w in D.terms():
        Z += pp[i]*qq[j]*w
    roots = [] if Z.TC()>0 and min(Z.coeffs())>0 else Z.intervals(inf=0,eps=sp.Rational(1,100))
    print(name, "D at t=0:", Z.TC(), "isolated roots on t>=0:", roots)
```
