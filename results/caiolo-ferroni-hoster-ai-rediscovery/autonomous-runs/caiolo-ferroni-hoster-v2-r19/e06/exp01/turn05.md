```python
import itertools
import sympy as s

# Enclose every realizable (n,L,I) in a polytope with few vertices.
# L>=n: the point-secant incidence matrix B has BB^t=11^t+D, D>0.
# I>=2n+L-3: starting with a basis, adding a point increases
# I-L by the number (at least two) of its secants with previous points.
# I<=(q+4)n-3(q+2): on [3,q+2] the chord majorizes n(n-1);
# thereafter this chord majorizes (q+1)n.
q=s.symbols("q", positive=True)
N=q*q+q+1
facets=[
    ("n3",(1,0,0),3),
    ("Ln",(-1,1,0),0),
    ("NL",(0,-1,0),-N),
    ("2L",(0,-2,1),0),
    ("mu",(-2,-1,1),-3),
    ("pen",(q+1,0,-1),0),
    ("pair",(q+4,0,-1),3*(q+2)),
]
pts={}
for cs in itertools.combinations(facets,3):
    A=s.Matrix([c[1] for c in cs])
    det=s.factor(A.det())
    if det==0:
        continue
    v=tuple(s.factor(f) for f in A.inv()*s.Matrix([c[2] for c in cs]))
    slacks=[s.factor(sum(x*y for x,y in zip(row,v))-b) for _,row,b in facets]
    good=tuple(k for k in range(2,65) if all(f.subs(q,k).is_finite
                    and f.subs(q,k)>=0 for f in slacks))
    if not good:
        continue
    pts[v]=good
t=s.symbols("t", nonnegative=True)
def nonnegative_after(f,k):
    n,d=map(s.expand,s.fraction(s.factor(f.subs(q,t+k))))
    a=s.Poly(n,t).all_coeffs()
    b=s.Poly(d,t).all_coeffs()
    if b[0]<0:
        a,b=[-x for x in a],[-x for x in b]
    return all(x>=0 for x in a+b) and b[-1]>0

# Prove the vertex list is stable past q=8. For excluded intersections,
# exhibit one strictly violated inequality, not just numerical evidence.
infinite=[]
for cs in itertools.combinations(facets,3):
    A=s.Matrix([c[1] for c in cs])
    det=s.factor(A.det())
    if det==0:
        continue
    assert nonnegative_after(det*det,8) and det.subs(q,8)!=0
    v=tuple(s.factor(f) for f in A.inv()*s.Matrix([c[2] for c in cs]))
    slacks=[s.factor(sum(x*y for x,y in zip(row,v))-b) for _,row,b in facets]
    if all(nonnegative_after(f,8) for f in slacks):
        if v not in infinite:
            infinite.append(v)
    else:
        assert any(nonnegative_after(-f,8) and f.subs(q,8)<0 for f in slacks)
for i,v in enumerate(infinite):
    print(i,v)
for k in range(2,9):
    vs={tuple(f.subs(q,k) for f in v) for v,good in pts.items() if k in good}
    print("q",k,"vertex count",len(vs),"extra versus stable formulas",
          vs-{tuple(f.subs(q,k) for f in v) for v in infinite})
```
