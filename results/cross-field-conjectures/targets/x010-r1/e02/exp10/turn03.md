```python
import itertools as it
import sympy as s

R = s.Rational
u, v = s.symbols("u v", real=True)
U, D, T, F = (v-u)/2, (2*u-v)/4, v-u/3, -v
assert s.expand(8*(1-U)*(1-D)) == 8-2*v+3*u*v-2*u**2-v**2

for t in (R(1,8), R(1,2)):
    H = [U-1, D-1, T-1-t, F-1-t, U+T-R(9,4)]
    vertices = set()
    for f,g in it.combinations(H,2):
        for sol in s.solve([f,g], [u,v], dict=True):
            if all(h.subs(sol) <= 0 for h in H):
                vertices.add((sol[u],sol[v]))
    X = []
    for side in H[:2]:
        pts = sorted((x for x in vertices if side.subs({u:x[0],v:x[1]}) == 0),
                     key=lambda x:x[1])
        assert len(pts) == 2
        X.extend(pts)
    M = s.Matrix([[1,x,y,x*y] for x,y in X]).T
    p = M.inv()*s.Matrix([1,0,0,0])
    assert min(p)>0
    A = sum(w*x*x for w,(x,y) in zip(p,X))
    B = sum(w*y*y for w,(x,y) in zip(p,X))

    (a,b),(c,d) = X[1],X[3]
    m = (d-b)/(c-a)
    k = b-m*a
    gap = (v+1+t)*(k+m*u-v)
    assert all(k+m*x-y>=0 and y+1+t>=0 for x,y in X)
    assert set(s.Poly(gap+v**2-(1+t)*k,u,v).monoms()) <= {(1,0),(0,1),(1,1)}
    assert B==(1+t)*k and 2*A+B==8 and B>1

    omit = (1,3) if t==R(1,8) else (0,2)
    edges = [e for e in it.combinations(range(4),2) if e!=omit]
    C = s.zeros(8,len(edges))
    for j,(a,b) in enumerate(edges):
        for l in range(2):
            C[2*a+l,j]=X[a][l]-X[b][l]
            C[2*b+l,j]=-C[2*a+l,j]
    f = s.Matrix([p[i]*z for i,(x,y) in enumerate(X) for z in (x,2*y)])
    J,params = C.gauss_jordan_solve(f)
    assert not params.rows and C*J==f and min(J)>0

    print("t, sites:", t,X)
    print("top chord m,k:",m,k,"max contact B, A:",B,A)
    print("masses",list(p),"conductances",list(zip(edges,J)))
    w=1/B
    assert all(h.subs({u:x,v:0})<=0 for h in H for x in (-2,2))
    assert w*A+(1-w)*4==R(7,2) and w*B==1
    print("vertex design mixing weight",w)
```
