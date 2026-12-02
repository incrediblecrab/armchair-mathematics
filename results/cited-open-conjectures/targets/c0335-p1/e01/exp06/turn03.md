```python
import numpy as np

# Certify whole height-three parameter regions, not just grid points.
# a,c are arbitrary nonnegative integers. The first two regions include
# the smallest root deficiency; fringe-high includes the smallest fringe
# deficiency. The disjoint regions omit b=2 as requested.
def params(region, a, c):
    if region == "root-r>=3":
        r = 3+a
        return r+c, r
    if region == "root-r=2":
        return 3+a, 2
    if region == "fringe-high":
        return 3+2*a+c, 2+a+c   # b-r-1=a, 2r-1-b=c
    if region == "fringe-low-r>=2":
        r = 2+a
        return 2*r+c, r
    return 3+a, 1

def powers(par, mult, k):
    count, depth = [1], [0]
    for i, p in enumerate(par[1:], 1):
        count.append(count[p]*mult[i])
        depth.append(depth[p]+1)
    moment = [w*d for w,d in zip(count,depth)]
    x = [1]*len(par)
    for j in range(k+1):
        mass = x.copy()
        for i in range(len(x)-1, 0, -1):
            mass[par[i]] += mult[i]*mass[i]
        y = [sum(w*u for w,u in zip(moment,x))]
        for i, p in enumerate(par[1:], 1):
            y.append(y[p]+mass[0]-2*mass[i])
        if j == k:
            return sum(count), x, y
        x = y

def cross(region, a, c, k):
    b,r = params(region,a,c)
    if region.startswith("root"):
        T = [1,r,b,b]
        q,z,t = r-1,r-2,r-1
    else:
        T = [1,b+1,r,b]
        if region == "fringe-high":
            q,z,t = r,2*r-1-b,r
        else:
            q,z,t = r-1,2*r-1,r
    # q full root branches, one partially filled branch, b-q empty
    # branches (empty only at depth 3). The partial branch has z full
    # leaf groups and one group with t leaves.
    par = [-1,0,1,2, 0,4,5,4,7,4, 0,10]
    mult = [1,q,b,b, 1,z,b,1,t,b-z-1, b-q,b]
    assert min(mult) >= 0 and 0 < t < b
    n,x,y = powers([-1,0,1,2],T,k)
    m,u,v = powers(par,mult,k)
    assert n == m and n-(1+(b+1)+(b+1)*b) == q*b*b+z*b+t
    return [yi*uj-xi*vj for xi,yi in zip(x,y) for uj,vj in zip(u,v)]

def certify(region, dim, k):
    origin = cross(region,0,0,k)
    if min(origin) <= 0:
        return False, ("origin", min(origin))
    # Every quotient entry has total degree <=3: it sums distances with
    # multiplicities that are products of at most three affine factors.
    # Hence every cross product has total degree <=3*(2*k+1).
    d = 6*k+3
    nc = d+1 if dim == 2 else 1
    V = np.array([[cross(region,a,c,k) for c in range(nc)]
                  for a in range(d+1)], dtype=object)
    nonzero = 0
    for s in range(d+1):
        U = V[0,:min(d-s+1,nc)]
        for t in range(len(U)):
            coeffs = U[0]
            least = min(coeffs)
            if least < 0:
                return False, ("negative Newton coefficient",s,t,
                               int(np.argmin(coeffs)),least)
            nonzero += sum(int(w != 0) for w in coeffs)
            U = U[1:]-U[:-1]
        V = V[1:]-V[:-1]
    # Newton basis binom(a,s)*binom(c,t) is nonnegative everywhere
    # on the integer quadrant; the strictly positive constant suffices.
    return True, (k,d,min(origin),nonzero)

for region,dim in [("root-r>=3",2),("root-r=2",1),("fringe-high",2),
                   ("fringe-low-r>=2",2),("fringe-r=1",1)]:
    for k in (2,3,4,5,6,8,10):
        ok, info = certify(region,dim,k)
        if ok:
            print("ALL PARAMETERS CERTIFIED: rho(T)>rho(C)",region,
                  "(k,degree bound,least constant,nonzero coefficients)",info,
                  flush=True)
            break
        print("certificate attempt", region,k,info,flush=True)
    else:
        print("region unresolved symbolically:",region,flush=True)
```
