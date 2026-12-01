```python
from math import comb
from itertools import accumulate
from sympy import Matrix

# Certify all integer field sizes at once. P=G(k=2), W=G(k=3)-P.
# The Bezoutian of P+tW and W is independent of t. If it is definite,
# P+tW cannot have a nonreal root z: evaluating at (z, conjugate(z))
# would give zero for the Hermitian form on (1,z,...,z^(m-1)).
R = 12

def gaussian(R, q):
    Q = [[1]]
    for n in range(1, R+1):
        row = Q[-1]
        Q.append([1]+[row[i-1]+q**i*row[i] for i in range(1,n)]+[1])
    return Q

def pencil(R, q, k, keep, Q):
    F, G = {(0,0): [1]}, {}
    for d in range(1,R+1):
        for j in range(0 if keep else 1,min(d,2)+1):
            if d-j > R-2:
                continue
            fd, h = [0]*(d+2), [0]*(d+1)
            for (e,l),v in F.items():
                if e >= d or j < l or d-j < e-l:
                    continue
                gap = d-e
                n = (k if (j,l)==(2,1) else Q[j][l])*Q[d-j][e-l]
                n *= q**(l*(d-j-e+l)) * (-1)**gap
                for i,t in enumerate(v):
                    w = n*t
                    fd[i] -= w
                    fd[i+gap+1] += w
                    if j==2:
                        h[i+gap] += w
            f = list(accumulate(fd[:-1]))
            F[d,j] = f
            if j == 2 and d >= 6:
                p = [a+b for a,b in zip(f,h)]
                assert p[-1]==0 and p[:-1]==p[-2::-1]
                g = []
                for i in range((d-1)//2+1):
                    g.append(p[i]-sum(g[t]*comb(d-1-2*t,i-t) for t in range(i)))
                G[d] = g
    return G

def bezout(p,w):
    m = len(p)-1
    B = [[0]*m for _ in range(m)]
    for i in range(1,m+1):
        for j in range(i):
            c = p[i]*w[j]-p[j]*w[i]
            for h in range(i-j):
                B[i-1-h][j+h] += c
    return B

def minors(B):
    a = [row[:] for row in B]
    m, prev, out = len(a), 1, []
    for i in range(m):
        pivot = a[i][i]
        out.append(pivot)
        if not pivot and i < m-1:
            return [int(Matrix(B)[:s,:s].det()) for s in range(1,m+1)]
        for j in range(i+1,m):
            for l in range(i+1,m):
                a[j][l] = (a[j][l]*pivot-a[j][i]*a[i][l])//prev
        prev = pivot
    return out

def newton(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    while out and not out[-1]:
        out.pop()
    return out

def bound(r,s):
    # A descending flag has degree <= binom(r,2) in q, since a
    # dimension d -> e transition has degree <= e(d-e).
    return 2*s*comb(r,2)

samples, orientations = {}, {}
qmax = 2+bound(R,(R-1)//2)+2
for q in range(2,qmax+1):
    Q = gaussian(R,q)
    for keep in (False,True):
        g2,g3 = [pencil(R,q,k,keep,Q) for k in (2,3)]
        for r,p in g2.items():
            m = len(p)-1
            if q > 4+bound(r,m):
                continue
            w = [b-a for a,b in zip(p,g3[r])]
            B = bezout(p,w)
            key = (keep,r)
            if q == 2:
                orientations[key] = 1 if B[0][0]>=0 else -1
                if r==6:
                    print("base q=2; keep,P,W,B:",keep,p,w,B,flush=True)
            for s,t in enumerate(minors(B),1):
                if q <= 4+bound(r,s):
                    samples.setdefault((keep,r,s),[]).append(t*orientations[key]**s)

for keep in (False,True):
    for r in range(6,R+1):
        degrees,issues,zeros = [],[],[]
        for s in range(1,(r-1)//2+1):
            v = samples[keep,r,s]
            c = newton(v)
            deg = len(c)-1
            assert deg <= bound(r,s)
            degrees.append(deg)
            if not c or c[0]<=0 or min(c)<0:
                issues.append((s,c[0] if c else None,[i for i,t in enumerate(c) if t<0][:10]))
            zeros.append(sum(t==0 for t in c))
            if r==6:
                print("r6 minor certificate keep,s,degree,first,last,min:",
                      keep,s,deg,c[0],c[-1],min(c))
        print("keep,r,orientation,degrees,internal zero counts,issues:",
              keep,r,orientations[keep,r],degrees,zeros,issues,flush=True)
```
