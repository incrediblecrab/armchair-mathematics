```python
from itertools import permutations
from math import comb
import numpy as np
from scipy.optimize import linprog

def fibres(n):
    return [(a, b, n-a-b) for a in range(n+1) for b in range(n-a+1)]

# Eisenstein integers are represented as a+b*w, w^2=-1-w.
def mul(x, y):
    a,b = x
    c,d = y
    return (a*c-b*d, a*d+b*c-b*d)

def coefficients(p):
    v = [(1,0)]
    for count,root in zip(p, [(1,0),(0,1),(-1,-1)]):
        for _ in range(count):
            v.append((0,0))
            for j in range(len(v)-1,0,-1):
                a,b = mul(v[j-1],root)
                c,d = v[j]
                v[j] = (a+c,b+d)
    return v

def run(r):
    n = 3+2*r
    d = (3**r-1)//2
    P = [p for p in fibres(9) if p[0]%3 == p[1]%3 == p[2]%3]
    R = fibres(n)
    v = {p:coefficients(p) for p in P+R}
    # Simultaneous permutations of F_3 are affine; the row degrees
    # are divisible by three. Interchange of the two marks is averaged.
    perms = list(permutations(range(3)))
    images = {p:[tuple(p[k] for k in s) for s in perms] for p in P+R}
    profiles = []
    for ip,p in enumerate(P):
        for q in P[ip:]:
            for t in R:
                u = (p,q,t)
                if any((min(a,b),max(a,b),c)<u
                       for a,b,c in zip(images[p],images[q],images[t])):
                    continue
                profiles.append(u)
    rows = [(i,j,K-i-j) for K in (3,21) for i in range(10)
            for j in range(i,10) if 0<=K-i-j<=n]
    B = np.array([2*comb(9,i)*comb(9,j)*comb(n,h) for i,j,h in rows],
                 dtype=np.int64)
    M = np.empty((len(rows),len(profiles)),dtype=np.int64)
    cuts = []
    for s,(p,q,t) in enumerate(profiles):
        cuts.append(18+n-max(sum(z) for z in zip(p,q,t)))
        for k,(i,j,h) in enumerate(rows):
            x = mul(v[p][i],v[q][j])
            y = mul(v[p][j],v[q][i])
            a,b = mul((x[0]+y[0],x[1]+y[1]),v[t][h])
            M[k,s] = b-2*a
    cuts = np.array(cuts)
    # If all forbidden split counts vanish, M x = B, where x counts
    # nonzero functional directions by profile and sum(x)=d.
    # An affine-span deficiency is allowed: keep constant profiles at cut=0.
    print("rank",r,"L",18+n,"directions",d,"rows",len(rows),
          "joint profile orbits",len(profiles),flush=True)
    for cut in (0,3,5,7):
        m = M[:,cuts>=cut]
        A = m / B[:,None]
        # Penalized artificial columns bound the numerical dual variables.
        eye = np.eye(len(B))
        lp = linprog(np.r_[np.ones(m.shape[1]),np.full(2*len(B),100000.)],
                     A_eq=np.column_stack((A,eye,-eye)), b_eq=np.ones(len(B)),
                     bounds=(0,None),method="highs-ds",
                     options={"time_limit":35.0})
        if not lp.success:
            print("cut",cut,"status",lp.message,flush=True)
            continue
        y = lp.eqlin.marginals
        # The floating search is not the certificate. Check an integer
        # linear combination against every allowed profile without overflow.
        w = [round(10**15*float(a)/int(b)) for a,b in zip(y,B)]
        lhs = sum(int(b)*z for b,z in zip(B,w))
        mx = max(0,max(np.array(w,dtype=object) @ m.astype(object)))
        gap = lhs-d*mx
        print("cut",cut,"columns",m.shape[1],"search objective",round(lp.fun,7),
              "exact lhs",lhs,"max column",mx,"lhs-d*max",gap,
              "artificial mass",sum(lp.x[m.shape[1]:]),
              "support",int(np.sum(lp.x[:m.shape[1]]>1e-8)),flush=True)
        if gap>0:
            print("certificate (i,j,h,multiplier)",
                  [(*row,z) for row,z in zip(rows,w) if z],flush=True)
            break

for r in (6,7):
    run(r)
```
