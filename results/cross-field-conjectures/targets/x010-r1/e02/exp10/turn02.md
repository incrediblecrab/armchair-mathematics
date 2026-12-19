```python
import itertools as it
import sympy as s

R = s.Rational
u, v = s.symbols("u v")
U, D, T, F = (v-u)/2, (2*u-v)/4, v-u/3, -v
assert s.expand(8*(1-U)*(1-D)) == 8-2*u-2*v+3*u*v-2*u**2-v**2

for t in (R(1,8), R(1,2)):
    H = [U-1, D-1, T-1-t, F-1-t, U+T-R(9,4)]
    vertices = set()
    for f,g in it.combinations(H,2):
        for sol in s.solve([f,g], [u,v], dict=True):
            if all(h.subs(sol) <= 0 for h in H):
                vertices.add((sol[u],sol[v]))
    # Order: lower U, upper U, lower D, upper D.
    X = []
    for side in H[:2]:
        pts = sorted((x for x in vertices if side.subs(dict(zip((u,v),x))) == 0),
                     key=lambda x:x[1])
        assert len(pts) == 2
        X.extend(pts)
    M = s.Matrix([[1,x,y,x*y] for x,y in X]).T
    p = M.inv()*s.Matrix([1,0,0,0])
    assert min(p)>0
    A = sum(w*x*x for w,(x,y) in zip(p,X))
    B = sum(w*y*y for w,(x,y) in zip(p,X))
    # Bound on both contact segments from bottom horizontal line and top chord.
    (a,b),(c,d) = X[1],X[3]
    m = (d-b)/(c-a)
    k = b-m*a
    gap = (v+1+t)*(k+m*u-v)
    assert all((k+m*x-y)>=0 and y+1+t>=0 for x,y in X)
    assert s.expand(gap+v**2-(1+t)*k).subs({u:0,v:0})==0
    assert set(s.Poly(s.expand(gap+v**2-(1+t)*k),u,v).monoms()) <= {(1,0),(0,1),(1,1)}
    assert B==(1+t)*k and 2*A+B==8 and B>1
    # All pairs were allowed in the search; try a shared sparse witness.
    edges = [e for e in it.combinations(range(4),2) if e!=(0,3)]
    C = s.zeros(8,len(edges))
    for j,(a,b) in enumerate(edges):
        for l in range(2):
            C[2*a+l,j]=X[a][l]-X[b][l]
            C[2*b+l,j]=-C[2*a+l,j]
    f = s.Matrix([p[i]*z for i,(x,y) in enumerate(X) for z in (x,2*y)])
    J,params = C.gauss_jordan_solve(f)
    assert not params.rows and C*J==f and min(J)>=0
    print("t, sites:", t,X)
    print("top chord m,k:",m,k,"max raw B, A:",B,A)
    den = s.ilcm(*(z.q for z in [*p,*J]))
    print("common denominator",den,"p numerators",list(den*p),
          "J numerators",list(den*J),"edges",edges)
    w=1/B
    assert w*A+(1-w)*4==R(7,2) and w*B==1
    print("vertex design mixing weight",w)
```
