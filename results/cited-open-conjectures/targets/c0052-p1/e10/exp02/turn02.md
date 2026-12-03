```python
from math import comb, gcd
from functools import reduce
from itertools import combinations_with_replacement
from collections import Counter
import numpy as np
from scipy.spatial import ConvexHull

H = [(a,b,c) for a in range(8) for b in range(8-a)
     for c in range((7-a-b)//2+1)]

def choose(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def sextic(h,R):
    a,b,c = h
    r = 2*R+1
    i = 7-b-2*c
    # Forward difference in the source x-exponent accounts for (x-1)^a.
    X = choose(r-i,i-a)
    x = choose(r-i-1,i-1-a)
    co = []
    for l in range(7):
        v,w = 2*l+1,13-2*l
        val = 0
        for s in range(b+1):
            j,k = R+s+c-l,R+b-s+c-(6-l)
            Y,y = choose(v+j,v),choose(v+j-1,v)
            Z,z = choose(w+k,w),choose(w+k-1,w)
            val += comb(b,s)*(X*(Y*Z-y*z)-x*(Y*z+y*Z+2*y*z))
        co.append(val)
    assert co == co[::-1]
    A = co[0]
    B = co[1]-6*A
    C = co[2]-15*A-4*B
    D = co[3]-20*A-6*B-2*C
    return (A,B,C,D)

def difference_rows(rows):
    out = []
    while rows:
        out.append(rows[0])
        rows = [tuple(y-x for x,y in zip(p,q)) for p,q in zip(rows,rows[1:])]
    return out

rows = [[sextic(h,R) for R in range(7,31)] for h in H]
newt = [difference_rows(s) for s in rows]
assert all(not any(u) for s in newt for u in s[22:])
print("states",len(H),"Newton coordinate signs",
      Counter((v>0)-(v<0) for s in newt for u in s[:22] for v in u))
print("row degrees", sorted(Counter(max((j for j,u in enumerate(s) if any(u)),default=-1)
                                    for s in newt).items()))

def disc(q):
    A,B,C,D = q
    return B*B*C*C-4*A*C**3-4*B**3*D-27*A*A*D*D+18*A*B*C*D

for R in (7,8,16,30):
    g = sextic((1,0,0),R)
    assert not any(sextic((0,0,0),R))
    N,i = 2*R+1,R-6
    def cheb(j):
        return N*comb(R+j,2*j)//(2*j+1)
    co = [comb(R+i,2*i)*cheb(j)*cheb(6-j)//N for j in range(7)]
    assert all(v==sum(g[k]*choose(6-2*k,j-k) for k in range(4)) for j,v in enumerate(co))
    if R in (7,30):
        print("actual one-block word",(N,),"i",i,"gamma",g,"discriminant",disc(g))

def mixed_scan(vectors):
    # 36 times the symmetric polarization, using
    # 3 disc = 4(B^2-3AC)(C^2-3BD) - (BC-9AD)^2.
    F,G,J = [],[],[]
    for A,B,C,D in vectors:
        F.append([2*B*b-3*(A*c+C*a) for a,b,c,d in vectors])
        G.append([2*C*c-3*(B*d+D*b) for a,b,c,d in vectors])
        J.append([B*c+C*b-9*(A*d+D*a) for a,b,c,d in vectors])
    tally = [0,0,0]
    first = None
    for i,j,k,l in combinations_with_replacement(range(len(vectors)),4):
        v = (2*(F[i][j]*G[k][l]+G[i][j]*F[k][l]
                +F[i][k]*G[j][l]+G[i][k]*F[j][l]
                +F[i][l]*G[j][k]+G[i][l]*F[j][k])
             -J[i][j]*J[k][l]-J[i][k]*J[j][l]-J[i][l]*J[j][k])
        if i==l:
            assert v == 36*disc(vectors[i])
        tally[1+(v>0)-(v<0)] += 1
        if v<0 and first is None:
            first = (i,j,k,l,v)
    return tally,first

for n in (0,23):
    signs,bad = mixed_scan([s[n] for s in rows])
    print("R",7+n,"all polarized entries (-,0,+)",signs,
          "first negative",None if bad is None else ([H[j] for j in bad[:4]],bad[4]))

rays = {}
for h,s in zip(H,newt):
    for j,u in enumerate(s[:22]):
        if any(u):
            div = reduce(gcd,u)
            rays.setdefault(tuple(x//div for x in u),(h,j))
rays_list = list(rays)
print("distinct nonzero primitive Newton rays",len(rays))
if all(sum(u)>0 for u in rays):
    pts = np.array([[x/sum(u) for x in u[:3]] for u in rays])
    hull = ConvexHull(pts)
    ids = list(map(int,hull.vertices))
    print("proposed normalized hull vertices",len(ids),"facets",len(hull.simplices))
    if len(ids)<=110:
        vv = [rays_list[i] for i in ids]
        signs,bad = mixed_scan(vv)
        print("proposed hull polarized entries (-,0,+)",signs,
              "first negative",None if bad is None else
              ([(rays[vv[j]],vv[j]) for j in bad[:4]],bad[4]))
```
