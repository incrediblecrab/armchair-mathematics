```python
import sympy as s
u,v,z = s.symbols("u v z", real=True)
V = [(-2,-2),(0,-1),(1,0),(2,2),(2,4),(-2,1)]
weights = [(1,0,2),(3,4,10),(23,18,58)]
gaps = [(u+2)*(1-u+v/2),
        (10+3*u-4*v)*(1-u+v),
        58-35*u+40*v+29*u*v-23*u**2-18*v**2]
for (a,b,C),g in zip(weights,gaps):
    rem = s.Poly(s.expand(g+a*u**2+b*v**2-C),u,v)
    assert set(rem.monoms()) <= {(1,0),(0,1),(1,1)}
    print("facet", (a,b,C), "gap at (2,z)", s.factor(g.subs({u:2,v:z})),
          "vertex gaps", [g.subs({u:i,v:j}) for i,j in V])
for f in [u+2,1-u+v/2,10+3*u-4*v,1-u+v]:
    assert all(f.subs({u:i,v:j})>=0 for i,j in V)
H = -s.hessian(gaps[2],(u,v))
assert H[0,0]>0 and H.det()>0 and all(gaps[2].subs({u:i,v:j})>=0 for i,j in V)
print("negative Hessian of last gap", H.tolist(), "det", H.det())

def check(X,p0,edges):
    total = sum(map(s.sympify,p0))
    p = [s.factor(m/total) for m in p0]
    X = [s.Matrix(x) for x in X]
    F = [s.zeros(2,1) for _ in X]
    for i,j,k in edges:
        f = (s.sympify(k)/total)*(X[i]-X[j])
        F[i] += f
        F[j] -= f
    for i in range(len(X)):
        assert all(s.cancel(r)==0 for r in F[i]-p[i]*s.diag(1,2)*X[i])
    return tuple(s.factor(sum(m*x[j]**2 for m,x in zip(p,X))) for j in (0,1))

L,D,T,h,W = (-2,1),(0,-1),(2,4),(1,0),(s.Rational(3,2),1)
front = [
    check([D,(0,s.Rational(5,2))],[35,14],[(0,1,20)]),
    check([L,D,h,T],[4,8,6,1],[(0,1,4),(1,2,8),(2,3,2)]),
    check([(-2,-2),L,h],[9,18,54],[(0,1,8),(0,2,6),(1,2,12)])
]
print("attained dictionary frontier",front)
for a,b,C in weights:
    print("attained-vertex slacks", [C-a*A-b*B for A,B in front])
print("capacity mixture",tuple((38*front[1][k]+3*front[2][k])/41 for k in (0,1)))

# Also check that the high-exit restriction is nonvacuous throughout the open side.
k = 2*(z-2)/3
c = 4*(3*z-5)
d = c/2+k
e = 2*(z-2)/(4-z)
p = [d,c+7*k/2,c/2,4*(z-2),1,k]
edges = [(0,1,d),(1,2,c),(2,3,c),(3,4,4),(4,5,e),(5,1,k)]
A,B = check([L,D,h,W,(2,z),T],p,edges)
print("high-exit family D_x/p_x",s.factor(4+e),
      "z=3 moments",(A.subs(z,3),B.subs(z,3)))
print("z=3 integer masses/cables (common normalization)",
      [s.sympify(3*m).subs(z,3) for m in p],
      [s.sympify(3*j).subs(z,3) for _,_,j in edges])
```
