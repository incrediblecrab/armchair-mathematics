```python
import itertools as it
import sympy as s

Q = s.Rational
e, z, r = Q(1,64), -Q(1001,337), Q(14501,3776)
L = lambda u: (u,(5*u+11)/2)
R = lambda u: (u,2*u-6)
X = [L(z-e**2), L(-1+3*e), R(2-e), R(4+2*e)]
M = s.Matrix([[1,u,v,u*v] for u,v in X]).T
p = M.inv()*s.Matrix([1,0,0,0])
A,B = [sum(w*x[d]**2 for w,x in zip(p,X)) for d in (0,1)]
assert min(p)>0 and 5*A+B==33
print("vertex masses:",list(p))
print("vertex moments:",A,B,"B - target:",B-Q(11,2))

# Seek a shorter certificate on the same six rational dictionary sites:
# mix a four-vertex design with the independent horizontal axis pair.
q = s.symbols('q')
edges = list(it.combinations(range(4),2))
F = {(i,j):s.Poly(q+(q-1)*X[i][0]*X[j][0]/A+
                  (q-r)*X[i][1]*X[j][1]/B,q) for i,j in edges}
lo = max(-f.nth(0)/f.nth(1) for f in F.values() if f.nth(1)>0)
hi = min(-f.nth(0)/f.nth(1) for f in F.values() if f.nth(1)<0)
assert all(f.nth(1)!=0 or f.nth(0)>=0 for f in F.values())
print("exact admissible q interval:",lo,hi)
if lo<=hi and B>=Q(11,2):
    k = (lo+hi)/2
    for d in range(1,10001):
        h = s.ceiling(d*lo)
        if h<=d*hi:
            k = Q(h,d)
            break
    factors = [f.eval(k) for f in F.values()]
    print("q:",k,"minimum cable factor:",min(factors))
    t = Q(11,2)/B
    Y = X+[L(-Q(11,5)),R(s.Integer(3))]
    w = [t*x for x in p]+[(1-t)*Q(15,26),(1-t)*Q(11,26)]
    J = {(i,j):t*p[i]*p[j]*F[i,j].eval(k) for i,j in edges}
    J[4,5]=(1-t)*Q(165,676)
    assert min(J.values())>=0 and min(w)>=0 and sum(w)==1
    for i,(u,v) in enumerate(Y):
        for d,load in enumerate((u,r*v)):
            force=sum(J.get(tuple(sorted((i,j))),0)*(Y[i][d]-x[d])
                      for j,x in enumerate(Y) if i!=j)
            assert force==w[i]*load
    moments=tuple(sum(h*x[d]**2 for h,x in zip(w,Y)) for d in (0,1))
    assert moments==(Q(11,2),)*2
    print("four-vertex mixture weight:",t,"verified moments:",moments)
```
