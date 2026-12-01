```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb
import numpy as np
from scipy.optimize import linprog

# Close the two unresolved lobes at q=4,n=12 by distinguishing a
# maximum-occupancy plane A. Every other plane belongs to exactly one
# pencil indexed by its intersection line with A.
q,n,N = 4,12,85
mul = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
pts = [v for v in product(range(4),repeat=3)
       if next((a for a in v if a),0)==1]
lines = [sum(1<<i for i,v in enumerate(pts)
             if not (mul[u[0]][v[0]]^mul[u[1]][v[1]]^mul[u[2]][v[2]]))
         for u in pts]
assert len(lines)==21 and all(L.bit_count()==5 for L in lines)
code = [1<<(5*i) for i in range(6)]
half = {(s.bit_count(),sum(code[(s&L).bit_count()] for L in lines))
        for s in range(1<<20)}
types = set()
for p,c in half:
    h = tuple((c>>(5*l))&31 for l in range(6))
    types.update(((p,h),(21-p,h[::-1])))
types = sorted((p,h) for p,h in types if p<=10)

@cache
def rank(a,b,c):
    return min(4,a+b+c,2+b+c,3+c)

@cache
def null(a,b,c):
    r = rank(a,b,c)
    if ((a and rank(a-1,b,c)<r) or (b and rank(a,b-1,c)<r) or
        (c and rank(a,b,c-1)<r)):
        return -1
    return a+b+c-r

@cache
def H(a,b,c):
    s = null(a,b,c)
    assert s>=0
    if a+b+c==0:
        return (1,)
    out = [0]*s+[(-1)**s]
    for i,j,k in product(range(a+1),range(b+1),range(c+1)):
        if (i,j,k)==(a,b,c) or null(i,j,k)<0:
            continue
        d = s-null(i,j,k)
        w = -(-1)**d*comb(a,i)*comb(b,j)*comb(c,k)
        for e,v in enumerate(H(i,j,k)):
            for f in range(d+1):
                out[e+f] += w*v
    assert out.pop()==0 and out==out[::-1]
    return tuple(out)

@cache
def G(l,p):
    a,b = l,p-l if p else 0
    h = H(a,b,n-a-b)
    assert len(h)==8
    g = []
    for j in range(4):
        g.append(h[j]-sum(v*comb(7-2*i,j-i) for i,v in enumerate(g)))
    return tuple(g)

U = G(0,0)
@cache
def row(p,h):
    # 1/N times the sum over all planes equals (q+1) Gamma.
    dl = lambda l: [a-b for a,b in zip(G(l,0),U)]
    dp = [a-b for a,b in zip(G(0,p),U)] if p>=4 else [0]*4
    v = [5*a+N*5*b for a,b in zip(U,dp)]
    for l in range(3,6):
        if not h[l]:
            continue
        mixed = ([a-b-c+d for a,b,c,d in zip(G(l,p),G(l,0),G(0,p),U)]
                 if p>=4 else [0]*4)
        for j,(a,b) in enumerate(zip(dl(l),mixed)):
            v[j] += N*h[l]*(a+5*b)
    return tuple(v)

def moments(p,h):
    return (1,p,comb(p,2),5*comb(p,3)-4*sum(m*comb(l,3) for l,m in enumerate(h)),
            *(h[l]*(5*(p-l)-(n-l)) for l in range(3,6)))

rhs = (N,21*n,5*comb(n,2),5*comb(n,3),0,0,0)
def value(g,t):
    a,b = t.as_integer_ratio()
    return sum(v*(-a)**i*b**(3-i) for i,v in enumerate(g))

grid = sorted({Fraction(s,16)*2**max(0,e)/2**max(0,-e)
               for s in range(16,32) for e in range(-18,6)})
lobes = []
for t in grid:
    z = value(U,t)
    if z:
        if not lobes or lobes[-1][0]!=(z>0):
            lobes.append((z>0,[]))
        lobes[-1][1].append(t)
assert [s for s,_ in lobes]==[True,False,True,False]
grids = [sorted(ts,key=lambda t:Fraction(abs(value(U,t)),value(U,-t)),reverse=True)
         for _,ts in lobes[1:3]]

def conditioned(k,h):
    # For each t, there are 4*h[t] other planes with t marked points on
    # their intersection line, and their total off-A occupancy is h[t]*(n-k).
    allowed = [(p,g,t) for p,g in types if p<=k for t in range(6)
               if h[t] and g[t] and 0<=p-t<=n-k]
    fs = [moments(p,g)+tuple(x for l in range(6) if h[l]
                               for x in (int(t==l),(p-t)*int(t==l)))
          for p,g,t in allowed]
    b = tuple(x-y for x,y in zip(rhs,moments(k,h)))+tuple(
        x for l in range(6) if h[l] for x in (4*h[l],(n-k)*h[l]))
    assert allowed and b[0]==N-1
    mat = np.array(fs,dtype=float)
    scale = np.maximum(1,np.max(np.abs(mat),axis=0))
    mat /= scale
    target = np.array(b,dtype=float)/((N-1)*scale)
    return allowed,fs,b,mat,scale,target

def witness(data,k,h,t,sg):
    allowed,fs,b,mat,scale,target = data
    C = 5*sg*value(U,t)
    assert C>0
    fixed = sg*value(row(k,h),t)
    vals = [sg*value(row(p,g),t) for p,g,_ in allowed]
    obj = np.array([v/C for v in vals])
    sol = linprog(obj,A_eq=mat.T,b_eq=target,bounds=(0,None),method="highs")
    if sol.success:
        mult = sol.eqlin.marginals
    elif sol.status==2:
        # Even if this anchor is impossible, require an independently
        # checkable inequality rather than trusting LP infeasibility.
        floor = (N/8-fixed/C)/(N-1)
        dual = linprog(np.zeros(mat.shape[1]),A_ub=np.vstack((mat,-target)),
                       b_ub=np.append(obj,-floor),bounds=(None,None),method="highs")
        if not dual.success:
            return None
        mult = dual.x
    else:
        return None
    D = 1<<34
    y = tuple(int(round(D*z)) for z in mult/scale)
    error = min(D*v-C*sum(a*c for a,c in zip(f,y)) for f,v in zip(fs,vals))
    lower = D*fixed+C*sum(a*c for a,c in zip(b,y))+(N-1)*error
    return Fraction(lower,D*N*C) if lower>0 else None

print("uniform gamma",U,"local types with p<=10",len(types),flush=True)
stats = Counter()
bounds,breaks,failed = [],{},[]
for k,h in types:
    if rhs[2]*2>(k-1)*rhs[1]:
        continue
    data = conditioned(k,h)
    cert = []
    for i,ts in enumerate(grids,1):
        for t in ts:
            bound = witness(data,k,h,t,(-1)**i)
            if bound is not None:
                cert.append(t)
                bounds.append(bound)
                break
        else:
            failed.append((k,h,i))
    if len(cert)==2:
        stats[k]+=1
        breaks[tuple(cert)] = breaks.get(tuple(cert),0)+1
print("anchor types fully certified by occupancy",sorted(stats.items()))
print("separator pairs, multiplicity",[(str(a),str(b),m) for (a,b),m in breaks.items()])
print("missing",failed)
if bounds:
    m = min(bounds)
    e = 0
    while m*(1<<e)<1:
        e+=1
    print("minimum certified signed margin / |uniform|",m,"at least 2^-"+str(e))
```
