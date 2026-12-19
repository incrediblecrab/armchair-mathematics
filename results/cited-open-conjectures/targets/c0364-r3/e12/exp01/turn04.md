```python
# Independent certificate for the smallest generator counts: work directly in
# LR tableau row multiplicities, not in hive coordinates or the ray lattice.
from itertools import combinations
from math import gcd
import numpy as np
import sympy as S
from scipy.optimize import linprog

def check(tag, inner, outer, a, expected):
    # Shape outer/inner, content (a,a,a,a,a). The last variable is scale M.
    cells = [(r,k) for r in range(10) for k in range(min(r+1,5))]
    n = len(cells)+1
    eye = S.eye(n)
    M = eye.row(n-1)
    zero = S.zeros(1,n)
    X = dict(zip(cells,(eye.row(i) for i in range(len(cells)))))
    def s(rs,ks):
        return sum((X[r,k] for r in rs for k in ks if (r,k) in X),zero)
    E = [s([r],range(5))-(outer[r]-inner[r])*M for r in range(10)]
    E += [s(range(10),[k])-a*M for k in range(5)]
    R = list(X.values())+[M]
    for r in range(1,10):
        for k in range(5):
            R.append((inner[r-1]-inner[r])*M+s([r-1],range(k))-s([r],range(k+1)))
    for r in range(10):
        for k in range(1,5):
            R.append(s(range(r),[k-1])-s(range(r+1),[k]))
    E,R = S.Matrix.vstack(*E),S.Matrix.vstack(*R)
    B = S.Matrix.hstack(*E.nullspace())
    D = R*B
    m,d = D.shape
    lp = linprog(np.r_[np.zeros(d),-np.ones(m)],A_ub=np.c_[-np.array(D,float),np.eye(m)],
                 b_ub=np.zeros(m),bounds=[(None,None)]*d+[(0,1)]*m,method="highs")
    assert lp.success
    rat = lambda xs:S.Matrix([S.Rational(float(x)).limit_denominator(10**6) for x in xs])
    sl = D*rat(lp.x[:d])
    assert min(sl)>=0
    F = [j for j,t in enumerate(sl) if not t]
    D0 = D[F,:]
    lp = linprog(np.zeros(len(F)),A_eq=np.array(D0.T,float),b_eq=np.zeros(d),
                 bounds=(1,None),method="highs")
    assert lp.success
    w = rat(lp.x)
    assert min(w)>0 and D0.T*w==S.zeros(d,1)
    B = S.Matrix.hstack(*E.col_join(R[F,:]).nullspace())
    assert B.cols==3
    for i,j in combinations(range(n-1),2):
        U = B[[i,j,n-1],:]
        if U.det():
            T = B*U.inv()
            if all(x.is_Integer for x in T):
                break
    else:
        raise AssertionError("no saturated row-coordinate pair")
    # T reconstructs every tableau-array coordinate from (u,v,M) integrally.
    H = set()
    for row in (R*T).tolist():
        a1,b,c = map(int,row)
        if a1 or b:
            g = gcd(a1,b,c)
            H.add((a1//g,b//g,c//g))
        else:
            assert c>=0
    pts=set()
    for (a1,b,c),(e,f,h) in combinations(sorted(H),2):
        det=a1*f-b*e
        if det:
            x,y=S.Rational(b*h-c*f,det),S.Rational(c*e-a1*h,det)
            if all(A*x+B*y+C>=0 for A,B,C in H):
                pts.add((x,y))
    assert len(pts)>=3
    facets=sorted(row for row in H if sum(dotx*x+doty*y+c==0 for x,y in pts
                  for dotx,doty,c in [row])>=2)
    dx,dy=min(x for x,y in pts),min(y for x,y in pts)
    assert dx.is_Integer and dy.is_Integer
    facets=sorted((A,B,int(C+A*dx+B*dy)) for A,B,C in facets)
    pts=sorted((x-dx,y-dy) for x,y in pts)
    def lattice(m):
        return [(x,y) for x in range(int(m*max(u for u,v in pts))+1)
                for y in range(int(m*max(v for u,v in pts))+1)
                if all(A*x+B*y+m*C>=0 for A,B,C in facets)]
    assert len(lattice(1))==expected
    print(tag,"(row,letter) 1-based:",tuple((cells[z][0]+1,cells[z][1]+1) for z in (i,j)),
          "subtract M times",(dx,dy),"facet triples Au+Bv+CM>=0:",facets)
    print("  vertices at M=1",pts,"base lattice points",lattice(1),
          "C(1..3)",[len(lattice(m)) for m in (1,2,3)],flush=True)

check("2233 minimum 7",(13,13,9,9,4,4,4,0,0,0),(18,18,14,14,10,10,7,7,4,4),10,7)
# Rebuild the other two witnesses from their nine printed boundary coordinates.
def expand(blocks,g,bot):
    vals=[bot]
    for t in reversed(g):
        vals.append(vals[-1]+t)
    return tuple(x for x,k in zip(reversed(vals),blocks) for _ in range(k))
for p,c in [((10,5,4,5,4,3,3,4,5),8),((6,3,6,3,3,3,3,3,3),10)]:
    check("2332 generator "+str(c), expand((2,3,3,2),p[1:4],0),
          expand((2,2,2,2,2),p[4:8],p[8]),p[0],c)
```
