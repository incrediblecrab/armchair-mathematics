```python
import itertools as it
import sympy as S
from sympy.polys.matrices import DomainMatrix

u = S.symbols("u")
x = S.symbols("x:4")
data = [
 [(1,1,0,2),(1,4,2,0),(1,5,2,0),(1,6,2,1),(4,4,8,0),(4,5,8,-4),(4,6,8,0),(5,5,8,0),(5,6,8,-4),(6,6,10,0)],
 [(0,0,0,2),(0,2,2,0),(0,3,2,0),(0,6,2,1),(2,2,8,0),(2,3,8,-4),(2,6,8,0),(3,3,8,0),(3,6,8,-4),(6,6,10,0)],
 [(0,0,-2,8),(0,1,-2,7),(0,3,0,4),(0,5,0,4),(0,6,-2,8),(1,1,-2,8),(1,3,0,4),(1,5,0,4),(1,6,-2,8),(3,3,8,0),(3,5,8,0),(3,6,0,4),(5,5,8,0),(5,6,0,4),(6,6,0,8)],
 [(0,0,-2,8),(0,1,-2,7),(0,2,0,4),(0,4,0,4),(0,6,-2,16),(1,1,-2,8),(1,2,0,4),(1,4,0,4),(1,6,-2,16),(2,2,8,0),(2,4,8,0),(2,6,16,4),(4,4,8,0),(4,6,16,4),(6,6,32,24)]
]
A = [S.zeros(7) for _ in data]
for H, entries in zip(A,data):
    for i,j,b,m in entries:
        H[i,j] = H[j,i] = b+m*u

# Interpolate the whole multiplier, not just its value at the base point.
# Certify by unisolvence on the translated integer simplex of degree 7
# with x3=1, then by homogeneity in x and the degree bound in u.
def nodes(n):
    return [(1+i,1+j,1+k,1) for i in range(n+1)
            for j in range(n+1-i) for k in range(n+1-i-j)]
def p(y):
    return (y[0]*y[1])**2 + 4*sum(y)*sum(S.prod(t) for t in it.combinations(y,3))
mons = [e for e in it.product(range(4),repeat=4) if sum(e)==3]
def mon(y,e):
    return S.prod(a**b for a,b in zip(y,e))
ys = nodes(7)
small = [ys.index(y) for y in nodes(3)]
V = S.Matrix([[mon(y,e) for e in mons] for y in ys])
inv = V[small,:].inv()
polynomials = []
for t in range(8):
    At = [H.subs(u,t) for H in A]
    vals = S.Matrix([sum((v*H for v,H in zip(y,At)),S.zeros(7)).det(method="domain-ge")/p(y)
                     for y in ys])
    coeff = inv*vals[small,:]
    assert V*coeff == vals
    polynomials.append(list(coeff))
coeff = S.Matrix([[u**j for j in range(8)]])*S.Matrix([[t**j for j in range(8)] for t in range(8)]).inv()*S.Matrix(polynomials)
print("generic exact multiplier:",S.factor(sum(c*mon(x,e) for c,e in zip(coeff,mons))),flush=True)

# At exceptional parameters the axis ranks can drop. Determine whether
# these are smaller pencils after removing a COMMON kernel or only
# degeneracies of L(1,1,0,0); the latter need not permit compression.
for f in [u, u-2, u-4, u**2-4*u+1, u**3-8*u**2+16*u-4]:
    if S.degree(f,u)==1:
        K = S.QQ
        t = K.convert(-f.subs(u,0))
    else:
        K = S.QQ.alg_field_from_poly(S.Poly(f,u))
        t = K.unit
    def dm(M):
        return DomainMatrix([[K.convert(M[i,j].subs(u,0))+K.convert(M[i,j].diff(u))*t
                              for j in range(M.cols)] for i in range(M.rows)],M.shape,K)
    stack = dm(S.Matrix.vstack(*A))
    allsum = dm(sum(A,S.zeros(7)))
    print("factor",f,"ranks stack, all, E, axes:",
          stack.rank(),allsum.rank(),dm(A[0]+A[1]).rank(),[dm(H).rank() for H in A],
          "compression indices",allsum.rref()[1],flush=True)
```
