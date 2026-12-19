```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import itertools as it
import math
from collections import Counter
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog, minimize

sg = (-1, 1)
tail = list(it.product(sg, repeat=2))

def canon(h):
    return h if next(x for x in h if x) > 0 else tuple(-x for x in h)

def orbit(h):
    return {canon((h[0], y*h[1], *(h[2+tail.index((y*i,z*j))] for i,j in tail)))
            for y,z in tail}

rays = set()
for typ in ("000011","001111","011112","111111","111113","111122","111223"):
    for v in set(it.permutations(map(int, typ))):
        ix = [i for i,x in enumerate(v) if x]
        for signs in it.product(sg, repeat=len(ix)-1):
            h = list(v)
            for i,t in zip(ix[1:], signs):
                h[i] *= t
            rays.add(tuple(h))
assert len(rays) == 3254

R = sorted({min(orbit(h)) for h in rays})
S = sorted({min(orbit((1,)+s)) for s in it.product(sg,repeat=5)})
H = np.array(R, dtype=np.int64)
A4 = np.array([[4*sum(abs(sum(x*y for x,y in zip(t,h))) for t in orbit(s))//len(orbit(s))
                 for h in R] for s in S], dtype=np.int64)
assert sum(len(orbit(h)) for h in R) == len(rays)
A = A4 / 4
H0,H1 = H[:,0],H[:,1]
P,Q,T = (H[:,2:].sum(axis=1), H[:,2:] @ np.array([i for i,j in tail]),
         H[:,2:] @ np.array([j for i,j in tail]))
print("ray/sign orbits:", len(R),len(S),"sign representatives:",S,flush=True)

def circle(t):
    x,y = t.numerator,t.denominator
    return y*y-x*x,2*x*y,y*y+x*x

def triple(p,q):
    x,y,k = circle(p)
    w,z,l = circle(q)
    v = [x*w,y*w,k*z,k*l]
    g = math.gcd(*v)
    v = tuple(i//g for i in v)
    assert sum(i*i for i in v[:3]) == v[3]**2
    return v

def float_b(u,d):
    a,b,c = np.array(u[:3])/u[3]
    x,y,z = np.array(d[:3])/d[3]
    return np.sqrt((x*(H0+a*P))**2+(y*(H1+b*Q))**2+(z*c*T)**2)

def exact_b2(u,d):
    a,b,c,k = u
    x,y,z,l = d
    return [(x*(int(i)*k+a*int(p)))**2 + (y*(int(j)*k+b*int(q)))**2 +
            (z*c*int(t))**2 for i,j,p,q,t in zip(H0,H1,P,Q,T)], (k*l)**2

def certificate(u,d,mass):
    N,D = exact_b2(u,d)
    scale = 4*sum(mass)
    av = np.array(mass,dtype=object) @ A4
    gaps = [D*int(v)**2-scale**2*n for n,v in zip(N,av)]
    i = min(range(len(gaps)), key=gaps.__getitem__)
    return F(gaps[i], D*scale**2), R[i]

def round_dist(p,den):
    p = np.maximum(0.,p)
    q = np.rint(den*p/p.sum()).astype(np.int64)
    return list(map(int,q))

rng = np.random.default_rng(20261204)
def randfrac():
    return F(int(rng.integers(1,100)),100)

cases = []
for _ in range(500):
    cases.append(("interior",tuple(randfrac() for k in range(4))))
for p in (F(1,16),F(1,5),F(1,3),F(1,2),F(2,3),F(7,8)):
    for q in (F(1,8),F(1,32),F(1,128),F(1,512),F(1,2048)):
        for t in (F(1,8),F(1,32),F(1,128),F(1,512),F(1,2048)):
            for r in (p, min(F(999,1000),p+q), F(1,1)-p):
                cases.append(("near", (p,q,r,t)))
for _ in range(300):
    pq = []
    for k in range(4):
        t = F(1,2**int(rng.integers(2,12)))
        pq.append([t, 1-t, randfrac()][int(rng.integers(3))])
    cases.append(("edge",tuple(pq)))
cases.insert(0,("control",(F(1,3),F(1,5),F(1,2),F(1,4))))

opts = dict(primal_feasibility_tolerance=1e-9,dual_feasibility_tolerance=1e-9)
vertices = {}
counts = Counter()
best = {}
unresolved = []
largest_pair_gain = (-1,None)
for group,par in cases:
    u,d = triple(*par[:2]),triple(*par[2:])
    bval = float_b(u,d)
    res = linprog(-bval,A_ub=A,b_ub=np.ones(len(S)),bounds=(0,None),method="highs-ds",options=opts)
    if not res.success:
        raise RuntimeError(res.message)
    val = -res.fun
    supp = np.flatnonzero(res.x>1e-8)
    key = tuple((int(i),F(float(res.x[i])).limit_denominator(100000)) for i in supp)
    assert max(sum(F(int(A4[j,i]),4)*v for i,v in key) for j in range(len(S))) == 1
    if key not in vertices or val > vertices[key][0]:
        vertices[key] = (val,par)
    counts[group,"tested"] += 1
    p = -res.ineqlin.marginals
    mass = round_dist(p,2**39)
    gap,worst = certificate(u,d,mass)
    if gap < 0:
        dual = linprog(np.r_[np.zeros(len(S)),-1],A_ub=np.column_stack((-A.T,np.ones(len(R)))),
                       b_ub=-bval,A_eq=[np.r_[np.ones(len(S)),0]],b_eq=[1.],
                       bounds=[(0,None)]*len(S)+[(None,None)],method="highs-ds",options=opts)
        if not dual.success:
            raise RuntimeError(dual.message)
        mass = round_dist(dual.x[:-1],2**39)
        gap,worst = certificate(u,d,mass)
    if gap >= 0:
        counts[group,"exact_upper_le_1"] += 1
    else:
        unresolved.append((val,group,par,key,gap,worst))
    if group not in best or val > best[group][0]:
        best[group] = val,par,key,gap
    U = np.array([[u[3],0,0],[0,u[3],0]]+[[u[0],i*u[1],j*u[2]] for i,j in tail])/u[3]
    Z = U*(np.array(d[:3])/d[3])
    pair = max((np.linalg.norm(x+y)+np.linalg.norm(x-y))/2 for x,y in it.combinations(Z,2))
    if val-pair > largest_pair_gain[0]:
        largest_pair_gain = val-pair,(group,par,val,pair,key)
    if group == "control":
        for den in (16,32,64,100,256,1000,10000,2**39):
            m = round_dist(p,den)
            g,h = certificate(u,d,m)
            if g>=0:
                print("exact control: u,d,orbit masses,min(d_h^2-b_h^2),ray,LP vertex:",
                      u,d,m,g,h,[(R[i],str(v)) for i,v in key],flush=True)
                break

print("counts:",dict(counts))
print("group numerical maxima:",best)
print("distinct exact feasible vertices:",len(vertices))
print("largest numerical advantage over any actual CHSH pair:",largest_pair_gain)
print("unresolved:",len(unresolved),sorted(unresolved,reverse=True)[:3],flush=True)

def angle(t):
    return 2*math.atan(float(t))

def vertex_score(angles,h,weights):
    p,q,r,t = angles
    a,b,c = math.cos(q)*math.cos(p), math.cos(q)*math.sin(p),math.sin(q)
    x,y,z = math.cos(t)*math.cos(r), math.cos(t)*math.sin(r),math.sin(t)
    i,j,P,Q,T = h
    return float(weights @ np.sqrt((x*(i+a*P))**2+(y*(j+b*Q))**2+(z*c*T)**2))

optimized = []
for key,(val,par) in sorted(vertices.items(),key=lambda kv:-kv[1][0])[:80]:
    ix = [i for i,v in key]
    w = np.array([float(v) for i,v in key])
    h = np.array([H0[ix],H1[ix],P[ix],Q[ix],T[ix]])
    out = (val, tuple(map(angle,par)))
    for start in [out[1]]+[tuple(rng.uniform(.02,1.55,4)) for _ in range(8)]:
        opt = minimize(lambda v:-vertex_score(v,h,w),start,method="L-BFGS-B",
                       bounds=[(0,math.pi/2)]*4,options={"ftol":1e-14,"gtol":1e-10,"maxiter":200})
        if -opt.fun > out[0]:
            out = -opt.fun,tuple(opt.x)
    optimized.append((out[0],val,out[1],[(R[i],str(v)) for i,v in key]))
print("optimized",len(optimized),"vertices; largest scores (floating, not certificates):")
for row in sorted(optimized,reverse=True)[:12]:
    print(row)
```
