```python
# Relax the five-triple tables to all monotone 15-bit tables, but retain
# the exact degree constraint on the diagonal response. Try to exclude
# BOTH crossings for every point of the resulting Bernstein polytope.
from itertools import combinations
from math import prod, isqrt, gcd
from functools import reduce

n = 15
def vertices(d):
    # q[k] is the increment from Hamming layer k to k+1. It is
    # nonnegative, sums to 1, and is a polynomial in k of degree < d
    # (Bernstein controls of R'/n in degree n-1). A vertex must have
    # d-1 independent active zeros, by perturbation and normalization.
    for Z in combinations(range(n),d-1):
        w = [prod(k-z for z in Z) for k in range(n)]
        if min(w)<0 and max(w)>0: continue
        g = reduce(gcd,w) * (-1 if max(w)<=0 else 1)
        yield [a//g for a in w]

def pair(w,anti,num,den):
    # Integer Bernstein controls in degree n+1, on a common positive
    # scale, of X=R-t and Y=p(1-p)(num/den-R'). If a single lambda
    # has Y+lambda X >= 0 for all vertices then the crossing is safe.
    W = sum(w)
    b = [0]
    for v in w: b.append(b[-1]+v)
    X,Y = [],[]
    for i in range(n+2):
        u = (n+1-i)*b[min(i,n)] + i*b[max(i-1,0)]
        X.append(den*n*(u-(n+1-i if anti else i)*W))
        Y.append(i*(n+1-i)*(num*W-den*n*(w[i-1] if 1<=i<=n else 0)))
    return X,Y

def feasible(pairs):
    lo,hi = None,None
    for X,Y in pairs:
        for x,y in zip(X,Y):
            if x>0:
                if lo is None or -y*lo[1]>lo[0]*x: lo=(-y,x)
            elif x<0:
                if hi is None or y*hi[1]<hi[0]*(-x): hi=(y,-x)
            elif y<0: return False
    return lo is None or hi is None or lo[0]*hi[1]<=hi[0]*lo[1]

def halves(v):
    m=len(v)-1
    a,b=[],[]
    for j in range(m+1):
        a.append(v[0]<<(m-j)); b.append(v[-1]<<(m-j))
        v=[x+y for x,y in zip(v,v[1:])]
    return a,b[::-1]

def certify(pairs,k=0,j=0):
    if feasible(pairs): return 1
    if j>=9: return ("unresolved",k,j)
    l,r=[],[]
    for x,y in pairs:
        xl,xr=halves(x); yl,yr=halves(y)
        l.append((xl,yl)); r.append((xr,yr))
    a=certify(l,2*k,j+1)
    if not isinstance(a,int): return a
    b=certify(r,2*k+1,j+1)
    return a+b if isinstance(b,int) else b

# d=0 constant, d=1 affine response, d=n follows at either crossing
# from covariance with Hamming weight and Cauchy-Schwarz.
for d in range(2,n):
    V=list(vertices(d))
    num,den=isqrt(d*10**10),10**5
    results=[certify([pair(w,a,num,den) for w in V]) for a in (False,True)]
    print("degree",d,"vertices",len(V),"dyadic leaves or first obstruction (diag,anti)",results,flush=True)
```
