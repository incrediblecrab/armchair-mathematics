```python
import itertools as it
import sympy as S

u = S.symbols("u")
data = [
 [(1,1,0,2),(1,4,2,0),(1,5,2,0),(1,6,2,1),(4,4,8,0),(4,5,8,-4),(4,6,8,0),(5,5,8,0),(5,6,8,-4),(6,6,10,0)],
 [(0,0,0,2),(0,2,2,0),(0,3,2,0),(0,6,2,1),(2,2,8,0),(2,3,8,-4),(2,6,8,0),(3,3,8,0),(3,6,8,-4),(6,6,10,0)],
 [(0,0,-2,8),(0,1,-2,7),(0,3,0,4),(0,5,0,4),(0,6,-2,8),(1,1,-2,8),(1,3,0,4),(1,5,0,4),(1,6,-2,8),(3,3,8,0),(3,5,8,0),(3,6,0,4),(5,5,8,0),(5,6,0,4),(6,6,0,8)],
 [(0,0,-2,8),(0,1,-2,7),(0,2,0,4),(0,4,0,4),(0,6,-2,16),(1,1,-2,8),(1,2,0,4),(1,4,0,4),(1,6,-2,16),(2,2,8,0),(2,4,8,0),(2,6,16,4),(4,4,8,0),(4,6,16,4),(6,6,32,24)]
]
A = [S.zeros(7) for _ in data]
for H, entries in zip(A,data):
    for i,j,b,m in entries: H[i,j]=H[j,i]=b+m*u

# Necessary plane condition, avoiding the lifted Pluecker system.
# Let U=image A_k, W=span of update vectors. The inverse formula at
# positive base points as s→∞ forces W ⊆ U. The coefficient of -d² is
# then a positive constant times det(L restricted to W-perp).
# On a(y)=0 that restriction must be singular identically in s.
# If H=Y|ker(A_k) has corank one, eliminate its nonsingular part.
# The leftover block has the form [sD+B, v; v^T, 0], with D>0 on
# U ∩ W-perp. Its determinant cannot vanish for all large s unless
# v=0. Thus Y ker(H) ⊆ W. Columns of Y K adj(H) give necessary
# vectors even at lower rank (the adjugate then vanishes).
eye=S.eye(7)
for k in (0,2):
    K=eye[:,[0,2,3]] if k==0 else S.Matrix.hstack(eye[:,2],eye[:,4],eye[:,3]-eye[:,5])
    assert A[k]*K==S.zeros(7,3)
    proj=([1,4,5,6] if k==0 else [0,1,3,6])
    vectors=[]
    for i,j in [(1,0),(0,1),(1,1),(1,2),(2,1),(1,3)]:
        if k==0:
            y=[0,4*i*(i+j),4*j*(i+j),-i*(i+4*j)]
            _,b,c,d=y
            assert b*b+4*b*c+4*b*d+4*c*d==0
        else:
            y=[i*(i+j),j*(i+j),0,-i*j]
            b,c,_,d=y
            assert b*c+b*d+c*d==0
        Y=sum((v*M for v,M in zip(y,A)),S.zeros(7))
        H=K.T*Y*K
        assert S.expand(H.det())==0
        V=(Y*K*H.adjugate()).applyfunc(S.factor)
        for t in range(3):
            v=V.extract(proj,[t])
            if v==S.zeros(4,1): continue
            g=S.Poly(S.gcd_list(list(v)),u)
            if g.LC()<0: g=-g
            w=v.applyfunc(lambda z:S.cancel(z/g.as_expr()))
            if not any(w==ww for _,_,ww in vectors):
                vectors.append((y,g.as_expr(),w))
    print("pair",k,"distinct normalized necessary directions")
    for y,g,w in vectors:
        print(y,"factor",S.factor(g),"direction",list(w))
    # Do NOT discard factors that might vanish at special u.
    V=S.Matrix.hstack(*(g*w for _,g,w in vectors))
    minors=[]
    for cols in it.combinations(range(V.cols),3):
        for rows in it.combinations(range(4),3):
            D=V.extract(rows,cols)
            facs=[S.gcd_list(list(D[:,j])) for j in range(3)]
            if 0 in facs: continue
            D=S.Matrix.hstack(*(D[:,j].applyfunc(lambda z:S.cancel(z/facs[j])) for j in range(3)))
            d=S.factor(D.det()*S.prod(facs))
            if d!=0: minors.append(d)
    print("gcd of all nonzero 3x3 minors:",S.factor(S.gcd_list(minors)) if minors else "ALL ZERO",flush=True)
```
