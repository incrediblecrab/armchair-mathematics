```python
import itertools
import sympy as s

E = list(itertools.combinations(range(7), 2))
M = [(0, 1), (2, 3), (4, 5)]
classes = [[i for i, e in enumerate(E) if e in M],
           [i for i, e in enumerate(E) if e not in M and 6 not in e],
           [i for i, e in enumerate(E) if 6 in e]]
C = s.Matrix(7, 21, lambda j, i: int(j in E[i]))
B = s.ones(21) + s.eye(21) - C.T*C
assert all(B[i,j] == int(set(E[i]).isdisjoint(E[j])) for i in range(21) for j in range(21))

# If P is PSD, -sqrt(W) P sqrt(W) is NSD. Its squared Frobenius
# distance from sqrt(W) B sqrt(W) is an exact upper bound on s+.
L = s.zeros(3, 21)
for i in classes[0] + classes[2]:
    L[E[i][0]//2, i] = 1
P0 = L.T*(s.eye(3)-s.ones(3)/3)*L
P1 = s.Rational(4,5)*C.T*(s.eye(7)-s.ones(7)/7)*C
U = s.zeros(21,3)
for j, I in enumerate(classes):
    for i in I:
        U[i,j] = s.Rational(1,len(I))
x, y, z = s.symbols('x y z')
mass = s.Matrix([x,y,z])
u,v,t = s.symbols('u v t')
for k,P in enumerate([P0,P1]):
    R = B+P
    H = U.T*(4*s.ones(21)-9*R.multiply_elementwise(R))*U
    gap = (mass.T*H*mass)[0]
    print("Gram",k,"class-averaged gap matrix:",H.tolist())
    cones = ([{x:u+v+t,y:v+t,z:t}, {x:u+v,y:v,z:v+t}]
             if k==0 else [{x:u,y:u+v,z:t}])
    for sub in cones:
        expr = s.Poly(gap.subs(sub, simultaneous=True),u,v,t)
        print("cone",sub,"gap",expr.as_expr(),"all coefficients nonnegative:",all(c>=0 for c in expr.coeffs()))

# An exact, nonuniform full-support example and a boundary-approach sequence.
X = s.symbols('X')
for a,b,c in [(2,3,5),(10,1,1),(100,1,1),(1000,1,1)]:
    w = U*s.Matrix([3*a,12*b,6*c])
    n = sum(w)
    Q = B*s.diag(*w)
    p = Q.charpoly(X).as_poly()
    intervals = p.intervals(eps=s.Rational(1,10**7))
    neg = [(l,r,m) for (l,r),m in intervals if r<0]
    assert sum(m for l,r,m in neg)==6
    trace2 = (w.T*B*w)[0]
    lo = (trace2-sum(m*l*l for l,r,m in neg))/n**2
    hi = (trace2-sum(m*r*r for l,r,m in neg))/n**2
    print((a,b,c),"n",n,"s+/n² between",
          s.floor(lo*10**8)/10**8,s.ceiling(hi*10**8)/10**8)
    if a==2:
        print("charpoly",s.factor(p.as_expr()),"trace2",trace2)
```
