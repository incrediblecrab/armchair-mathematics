```python
import itertools as it
import math
import numpy as np

V = np.array([v for v in it.product((-1,1), repeat=3) if math.prod(v)==1], dtype=int)
E = [v for v in it.product(range(-2,3), repeat=3)
     if math.gcd(*v)==1 and next(x for x in v if x)!=-abs(next(x for x in v if x))]
# Unoriented planes: signed permutations preserving V, plus reversal of (n,k).
def rep(n,k):
    return max(tuple(s*t*x for t,x in zip(a,b))+(s*k,)
               for a in V for b in it.permutations(n) for s in (-1,1))
cuts = set()
raw = 0
for n in E:
    h = V @ n
    for k in range(2*min(h)+1, 2*max(h)):
        raw += 1
        cuts.add(rep(n,k))

def clipped(n,k):
    h = 2*(V @ n)-k
    X = [v for v,d in zip(V,h) if d<=0]
    for i,j in it.combinations(range(4),2):
        if h[i]*h[j]<0:
            X.append((h[j]*V[i]-h[i]*V[j])/(h[j]-h[i]))
    return np.array(X, dtype=float)

def F(X,N,e):
    e = np.array(e)
    ee = e@e
    P = ee*N - (N@e)[:,None]*e
    P = P[np.any(P!=0,axis=1)]
    P = P / np.linalg.norm(P,axis=1)[:,None]
    h = X@e
    levels = sorted(set(np.round(h,12)))
    pairs = list(it.combinations(range(len(X)),2))
    widths = []
    for z in levels:
        pts = list(X[np.abs(h-z)<1e-10])
        for i,j in pairs:
            if min(h[i],h[j])+1e-10 < z < max(h[i],h[j])-1e-10:
                pts.append(X[i]+((z-h[i])/(h[j]-h[i]))*(X[j]-X[i]))
        widths.append(np.ptp(np.array(pts)@P.T,axis=0))
    total = 0.
    for z,Z,a,b in zip(levels,levels[1:],widths,widths[1:]):
        knots = [0.,1.]
        for i,j in it.combinations(range(len(a)),2):
            d,D = a[i]-a[j],b[i]-b[j]
            if d*D<0:
                knots.append(d/(d-D))
        knots = np.array(sorted(knots))
        w = (a[None,:]+knots[:,None]*(b-a)[None,:]).min(axis=1)
        total += (Z-z)*np.dot(np.diff(knots),(w[1:]+w[:-1])/2)
    return total/math.sqrt(ee)

print("directions, cuts, cut orbits:",len(E),raw,len(cuts))
print("F_x(T):",F(V,V,(1,0,0)))
res = []
for r in sorted(cuts):
    n,k = np.array(r[:3]),r[3]
    N = np.vstack([V,n])
    ans = []
    for s in (1,-1):
        X = clipped(s*n,s*k)
        ans.append(min((F(X,N,e),e) for e in E))
    res.append((sum(x[0] for x in ans),r,*ans))
res.sort()
target = math.sqrt(2)
print("below/equal/above (tol 1e-9):",
      [sum(s==j for s in [int(a>target+1e-9)-int(a<target-1e-9) for a,*_ in res])
       for j in (-1,0,1)])
print("best 10:")
for row in res[:10]: print(row)
print("least strictly above:",next((row for row in res if row[0]>target+1e-9),None))
```
