```python
from itertools import combinations, product
from fractions import Fraction as F
from random import Random

def projective_points(q, d):
    return [(0,)*i + (1,) + tail for i in range(d)
            for tail in product(range(q), repeat=d-1-i)]

def check(q):
    pts = projective_points(q, 5)
    idx = {v:i for i,v in enumerate(pts)}
    levels = [[0]]
    for r in range(1,6):
        coeffs = projective_points(q,r)
        flats = []
        for piv in combinations(range(5),r):
            free = [(i,j) for i in range(r) for j in range(piv[i]+1,5) if j not in piv]
            for vals in product(range(q),repeat=len(free)):
                rows = [[int(j==piv[i]) for j in range(5)] for i in range(r)]
                for (i,j),v in zip(free,vals):
                    rows[i][j] = v
                flat = 0
                for a in coeffs:
                    v = tuple(sum(ai*bi for ai,bi in zip(a,col))%q for col in zip(*rows))
                    flat |= 1<<idx[v]
                flats.append(flat)
        assert len(set(flats)) == len(flats)
        levels.append(flats)
    V = len(pts)
    T = q*q+q+1
    H = q*T+1
    top = levels[5][0]
    assert list(map(len,levels)) == [1,V,(q*q+1)*V,(q*q+1)*V,V,1]
    sub = {(b,r):[a for a in levels[r] if a&b==a]
           for j in range(1,6) for b in levels[j] for r in range(j-1,j)}
    lines_in = {h:[l for l in levels[2] if l&h==l] for h in levels[4]}
    sup = {(b,r):[a for a in levels[r] if a&b==b]
           for j in range(5) for b in levels[j] for r in range(j+1,6)}
    coordinate_h = sum(1<<i for i,v in enumerate(pts) if v[0]==0)
    exchange = coordinate_h ^ (coordinate_h & -coordinate_h)
    exchange |= (top ^ coordinate_h) & -(top ^ coordinate_h)
    rng=Random(7300+q)
    samples=[("hyperplane exchange",exchange),
             ("affine slab",sum(1<<i for i,v in enumerate(pts) if v[0] and v[1] in (0,1)))]
    for n in (H,H+1,V//2):
        samples.append(("random "+str(n),sum(1<<i for i in rng.sample(range(V),n))))
    for name,X in samples:
        n = X.bit_count()
        trace={b:(X&b).bit_count() for level in levels for b in level}
        rank={0:0}
        for j in range(1,6):
            for b in levels[j]:
                rank[b]=next((rank[a] for a in sub[b,j-1] if trace[a]==trace[b]),j)
        assert rank[top]==5
        kept=[set(b for b in level if rank[b]==j) for j,level in enumerate(levels)]

        # Definitions alone: write Z_y(s,t)=y^d. Then the twisted reverse
        # kernel is Z_{-x}^{-1} Z_{-1}, and H*=S^{-1} Z_{-x} with
        # S=(Z_{-1}-x Z_{-x})/(1-x). Evaluate its polynomial entries,
        # including at x=1, by triangular solves on the actual flat lattice.
        def kernel(x):
            S=[(-1)**d*sum(x**i for i in range(d+1)) for d in range(6)]
            col={top:1}
            for j in range(4,-1,-1):
                for b in kept[j]:
                    col[b]=(-x)**(5-j)-sum(S[r-j]*sum(col[a] for a in sup[b,r] if a in kept[r])
                                             for r in range(j+1,6))
            return col[0]
        A,C=kernel(0),kernel(-1)
        B,rem=divmod(kernel(1)-16*A-C,4)
        assert rem==0 and kernel(-2)==A-2*B+4*C
        D=(q-1)*B-2*A-(q-1)**2*C

        # Exact signed-flag identity underlying the density certificate.
        g1,g2=q*(q*q+1),q*q*(q+1)
        gain_line=sum((0,g1,g2)[rank[b]] for b in levels[2])
        loss_plane=0
        for b in levels[3]:
            z=trace[b]
            loss_plane+=(0,q*(q+1),q*(q+1)+q*(q-1)*z,2*q*q)[rank[b]]
        gain_hyp=0
        for h in levels[4]:
            z=trace[h]
            if rank[h]==3:
                loss=(q-1)*(q-z+sum(trace[l]-q for l in lines_in[h] if rank[l]==2))
            else:
                loss={0:q*(q+1),1:q*(q-1),2:(q-1)*(1-z),4:0}[rank[h]]
            gain=q*(q+1)-loss
            assert gain >= 2*q*(z>0)+q*(q-1)*(rank[h]==4)
            gain_hyp+=gain
        slope=q*q*(q**3-q*q-q-1)
        assert D==-q*(q+1)+n*slope+gain_line-loss_plane+gain_hyp

        y=n-H
        L=(q*q*(q+1)*(q*q-q-1)
           +F((q-1)*(q**6+3*q**5+2*q**4+3*q**3+q*q-q-2),T-2)*y
           +F(q**3-q-2,T-2)*y*y)
        assert D>=L>0
        print("q",q,name,"n",n,"gamma",(A,B,C),"D",D,
              "density bound",L,"ratio",F(B*B,A*C))
for q in (2,3):
    check(q)
```
