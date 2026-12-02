```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb, prod

def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0

@cache
def branch(h, ns):
    groups = sorted(Counter(ns).items())
    choices = [[(i,j) for j in range(min(s,(h-1)//2)+1)
                for i in range(min(s-j,h-1-2*j)+1)] for n,s in groups]
    rank = lambda a: sum(i+2*j for i,j in a)
    proper = [a for a in product(*choices) if rank(a)<h]
    top = tuple((0,s) for n,s in groups)
    assert rank(top)>=h
    states = proper+[top]
    def sub(a,b):
        return prod(C(v,j)*sum(C(u,i-l)*C(v-j,l)*n**l for l in range(i+1))
                    for (n,s),(i,j),(u,v) in zip(groups,a,b))
    return ([rank(a) for a in proper]+[h],
            [[sub(a,b) for a in proper]+[int(b==top)] for b in states])

@cache
def dual(R, na, nb):
    ra, za = branch(3,na)
    rb, zb = branch(R-2,nb)
    flats = sorted((u+v,i,j) for i,u in enumerate(ra)
                   for j,v in enumerate(rb) if u+v<R)
    flats.append((R,len(ra)-1,len(rb)-1))
    # A=(zeta^rev)^sgn; B=zeta^sgn; K=A^{-1}B.
    # Since bar(K)=(K-x*Id)/(x-1), H*=D^{-1}A, D=(x*A-B)/(x-1).
    F = []
    for r,i,j in flats:
        if not r:
            F.append([1])
            continue
        sums = [[0]*(r-d+1) for d in range(r+1)]
        for (u,a,b),f in zip(flats,F):
            m = za[i][a]*zb[j][b]
            if m:
                d = r-u
                assert d>0
                for e,v in enumerate(f):
                    sums[d][e] += m*v
        f = [0]*(r+1)
        for d in range(1,r+1):
            for e,v in enumerate(sums[d]):
                w = (-1)**(d+1)*v
                for k in range(e,e+d+1):
                    f[k] += w
        F.append(f)
    H = f.copy()
    for d in range(1,R+1):
        for e,v in enumerate(sums[d]):
            H[e+d] += (-1)**d*v
    assert H.pop()==0 and H==H[::-1]
    g = []
    for i in range((R-1)//2+1):
        g.append(H[i]-sum(v*C(R-1-2*j,i-j) for j,v in enumerate(g)))
    return tuple(H),tuple(g)

def difference(k):
    return [(v,(-1)**(k-v)*C(k,v)) for v in range(k+1)]

def certificate(R):
    # At fixed s,t take mixed length differences about length 2;
    # then take count differences about s0,t0. Each chain can use at
    # most cap-1 distinct lines before the branch top, so after marking i
    # lines the remaining count degree is at most cap-1-i.
    rows = []
    for i,j in product(range(3),range(4)):
        s0,t0 = (max(2,i),max(2,j)) if R==6 else (2,3)
        for k,l in product(range(3-i) if R==6 else [0],
                           range(4-j) if R==6 else [0]):
            v = [0]*((R-1)//2+1)
            for (a,A),(b,B),(u,U),(w,W) in product(
                    difference(k),difference(l),difference(i),difference(j)):
                na = (2,)*(s0+a-u)+(3,)*u
                nb = (2,)*(t0+b-w)+(3,)*w
                g = dual(R,na,nb)[1]
                for e,x in enumerate(g):
                    v[e] += A*B*U*W*x
            rows.append(((i,j,k,l),tuple(v)))
    return rows

def elementary(z,i):
    a = [1]+[0]*i
    for v in z:
        for j in range(i,0,-1):
            a[j] += v*a[j-1]
    return a[i]

for R,na,nb in [(6,(3,4,9),(3,5,7,11)), (7,(3,11),(4,7,19))]:
    rows = certificate(R)
    print("rank",R,"nonzero rows",sum(any(v) for key,v in rows),"base gamma",rows[0][1])
    points = [(-1,1),(-1,4),(0,1)] if R==6 else [(-5,1),(-1,1),(-1,8),(0,1)]
    for p,q in points:
        vals = [sum(x*p**e*q**(len(v)-1-e) for e,x in enumerate(v)) for key,v in rows]
        print("point",p,q,"scaled extrema",min(vals),max(vals))
    H,g = dual(R,na,nb)
    reconstructed = [0]*len(g)
    for (i,j,k,l),v in rows:
        weight = elementary([n-2 for n in na],i)*elementary([n-2 for n in nb],j)
        if R==6:
            weight *= C(len(na)-max(2,i),k)*C(len(nb)-max(2,j),l)
        for e,x in enumerate(v):
            reconstructed[e] += weight*x
    assert tuple(reconstructed)==g
    if R==6:
        a,b,c = g
        D = b*b-4*a*c
    else:
        d,c,b,a = g
        D = b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d
    print("asymmetric instance",na,nb,"H increasing",H,"gamma",g,"discriminant",D)
```
