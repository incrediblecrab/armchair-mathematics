```python
import itertools
import sympy as s
from sympy.polys.matrices import DomainMatrix

Q = s.Rational
c = s.symbols('c')  # c = 1-1/rho, in (0,1)
t = 1-c
a, b = Q(1,8), 7*c/48
# Rescale the raw vertical coordinate by t; this commutes with Lambda.
L = lambda u: (u, t*(u-3)/4)
Y = lambda h: (h-c/3, 2*c/3+h/4)
X = [L(u) for u in map(Q,[-1,Q(-3,4),0,Q(3,4),1])] + [Y(-a),Y(b)]
edges = list(itertools.combinations(range(7),2))
names = [f'p{i}' for i in range(7)] + [f'J{i}{j}' for i,j in edges]
M = s.zeros(17,28)
d = s.Matrix([0]*14+[1,c,t*c/2])
for i,(u,v) in enumerate(X):
    M[2*i,i], M[2*i+1,i] = -u,-v
    M[14,i],M[15,i],M[16,i] = 1,u**2,v**2
for k,(i,j) in enumerate(edges,7):
    for h,scale in enumerate([1,t]):
        M[2*i+h,k] = scale*(X[i][h]-X[j][h])
        M[2*j+h,k] = -M[2*i+h,k]

supports = [
    'p0 p1 p4 p5 p6 J05 J06 J16 J45 J46 J56',
    'p0 p1 p3 p4 p5 p6 J05 J06 J16 J36 J45 J46',
    'p0 p3 p4 p5 p6 J04 J05 J06 J36 J45 J46']
for tag,support in zip(['low','middle','high'],supports):
    keys = support.split()
    N = M[:,[names.index(k) for k in keys]]
    rows = list(N.subs(c,Q(1,2)).T.rref()[1])
    assert len(rows)==len(keys)
    aug = DomainMatrix.from_Matrix(N[rows,:].row_join(d[rows,:]))
    num,den = aug[:,:-1].solve_den(aug[:,-1:])
    sol = (num.to_Matrix()/aug.domain.to_sympy(den)).applyfunc(s.factor)
    assert all(s.cancel(z)==0 for z in N*sol-d)
    print(tag,"exact symbolic solution")
    factors = {}
    for key,val in zip(keys,sol):
        print(key, val)
        for pol in s.fraction(val):
            for f,_ in s.factor_list(pol,c)[1]:
                if f not in factors:
                    factors[f] = [ab for ab,m in s.polys.polytools.intervals(
                        f,eps=Q(1,10**8)) if ab[1]>0 and ab[0]<1]
    cuts = sorted((ab,f) for f,ls in factors.items() for ab in ls)
    for (lo,hi),f in cuts:
        print("cut",str(f),lo,hi)
    bounds = [(0,0)]+[ab for ab,f in cuts]+[(1,1)]
    for (_,lo),(hi,_) in zip(bounds,bounds[1:]):
        if lo>=hi: continue
        x=(Q(lo)+hi)/2
        bad=[k for k,z in zip(keys,sol) if z.subs(c,x)<0]
        print("interval",float(lo),float(hi),"negative:",bad)
```
