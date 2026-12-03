```python
from collections import defaultdict
from functools import cache
from itertools import permutations, product

# Try to certify that finitely many parameter pairs represent the ENTIRE
# proposed family. Split it into two sectors with m,d independently >= 0:
# sector 0: (a,b)=(1+m+d,m); sector 1: (a,b)=(1+m,1+m+d).
# A cell fixes each of m,d at its base or lets it increase without bound.
V = [(i*s,j*t) for i,j in permutations((1,2))
                 for s,t in product((1,-1),repeat=2)]

@cache
def ell(A,B,i,j):
    # Number of affine root hyperplanes separating the two alcoves.
    return (abs(2*A - (-1 in (i,j))) + abs(2*B - (-2 in (i,j))) +
            abs(A-B - (i in (-1,2))) + abs(A+B - (i<0)))

def rot(r,A,B):
    return ((-A,B),(A,-B),(B,A),(-B,-A))[r]

@cache
def finite(r,i,j):
    def f(k):
        a,b = rot(r,(k==1)-(k==-1),(k==2)-(k==-2))
        return a+2*b
    return f(i),f(j)

def right0(h):
    A,B,i,j,*C = h
    return (A+(i==1)-(i==-1),B+(i==2)-(i==-2),-i,j,*C)

class Unstable(Exception):
    pass

def certify(sector,m,d,M,D):
    a,b = (1+m+d,m) if sector==0 else (1+m,1+m+d)
    # A vertex carries both its affine map at the base and the changes
    # (A_m,B_m,A_d,B_d) in translation per unbounded parameter.
    C = (-M,M,-D if sector==0 else 0,D if sector==1 else 0)
    S = 6*M+4*D
    @cache
    def cl(A,B,i,j,P,Q):
        n = ell(A,B,i,j)
        if ell(A+P,B+Q,i,j) != n+S:
            raise Unstable('length')
        return n
    def length(h):
        A,B,i,j,P,Q,U,Vv = h
        return cl(A,B,i,j,P+U,Q+Vv)
    # All four absolute-value terms must attain equality in the triangle
    # inequality: S is the sum of the rootwise absolute changes in the two
    # directions separately. Thus length grows by exactly 6 per m-step
    # and 4 per d-step everywhere in this cell, not just at the next point.
    x = (-a,b,1,2,*C)
    y = (-a,b,2,1,*C)
    z = right0(y)
    n0 = length(x)
    assert length(right0(x))==n0-1 and length(y)==n0+1 and length(z)==n0+2
    ranks = defaultdict(set)
    for i,j in V:
        g = (-a-1,b+1,i,j,*C)
        w = max((g,right0(g)),key=length)
        ranks[length(w)].add(w)
    depth = max(ranks)-n0
    assert depth<=11
    # F=length(t_(A,B))=4 max(|A|,|B|)+2 min(|A|,|B|); |ell-F|<=4.
    # A cover has |delta F|<=9. Along any primitive mirror normal, F
    # grows with slope >=2 away from the finite mirror on BOTH sides.
    # Hence a cover's translation is within 4 normal steps of either
    # (A,B) or its finite reflection. These are all candidates, at every
    # parameter value, including when a mirror passes near the base point.
    dirs = ((1,0),(0,1),(1,-1),(1,1))
    for n in range(n0+depth,n0,-1):
        for A,B,i,j,P,Q,U,H in ranks[n]:
            for r,(dx,dy) in enumerate(dirs):
                ii,jj = finite(r,i,j)
                for X,Y,p,q,u,h in ((A,B,P,Q,U,H),
                                     (*rot(r,A,B),*rot(r,P,Q),*rot(r,U,H))):
                    for k in range(-4,5):
                        XX,YY = X+k*dx,Y+k*dy
                        if cl(XX,YY,ii,jj,p+u,q+h) == n-1:
                            ranks[n-1].add((XX,YY,ii,jj,p,q,u,h))
    # Certify that distinct maps do not coalesce, and that all reflection
    # tests have the same truth value throughout the cell. The tangential
    # projections for the four mirror directions are B,A,A+B,A-B.
    verts = set.union({x,y,z},*ranks.values())
    for i,j in ((1,0),(0,1),(1,1),(1,-1)):
        vals = sorted({(i*A+j*B,i*P+j*Q,i*U+j*H)
                       for A,B,_,__,P,Q,U,H in verts})
        for (c,p,q),(cc,pp,qq) in zip(vals,vals[1:]):
            if c==cc or p>pp or q>qq:
                raise Unstable('projection')
    return len(verts),depth

def run():
    for sector in range(2):
        def first(m,d,M,D):
            tried = []
            for shift in range(0,81,4):
                mm,dd = m+shift*M,d+shift*D
                try:
                    nv,depth = certify(sector,mm,dd,M,D)
                    return mm,dd,nv,depth
                except Unstable as err:
                    tried.append((mm,dd,str(err)))
            raise RuntimeError(('no stable cell',sector,tried))
        K,KK,nv,depth = first(8,8,1,1)
        assert K==KK
        print('sector',sector,'certified quadrant m,d >=',K,
              'vertices',nv,'depth',depth,flush=True)
        # Cover the two strips left out of the quadrant. Print the initial
        # point of the certified ray for each small fixed coordinate.
        bounds = [[],[]]
        for k in range(K):
            bounds[0].append(first(k,K,0,1)[1])
            bounds[1].append(first(K,k,1,0)[0])
        print('sector',sector,'d-ray starts for m=0..K-1:',bounds[0],flush=True)
        print('sector',sector,'m-ray starts for d=0..K-1:',bounds[1],flush=True)
        print('finite representatives sufficient: 0<=m<=%d, 0<=d<=%d' %
              (max(K,*bounds[1]),max(K,*bounds[0])),flush=True)

run()
```
