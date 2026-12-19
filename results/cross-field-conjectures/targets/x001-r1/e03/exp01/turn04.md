```python
import itertools as it
import math
from fractions import Fraction as F

import numpy as np
from scipy.optimize import linprog

# Certify a neighborhood in all four base directions AND the tilt,
# simultaneously for every fifth angle. Only selected pair moments are fixed.
S = np.array([(1,)+s for s in it.product((-1,1), repeat=4)], dtype=int)
rays = set()
for shape in [(0,0,0,1,1), (0,1,1,1,1), (1,1,1,1,2)]:
    for pat in set(it.permutations(shape)):
        for sg in it.product((-1,1), repeat=5):
            h = tuple(i*j for i,j in zip(pat,sg))
            if next(k for k in h if k)>0:
                rays.add(h)
R = np.array(sorted(rays))
A = abs(R @ S.T)
supports = [tuple(np.flatnonzero(h)) for h in R]
wi = [()] + list(it.combinations(range(5),2)) + list(it.combinations(range(5),4))
W = np.array([np.prod(S[:,ix],axis=1,dtype=int) for ix in wi])
assert A.shape==(140,16) and np.array_equal(W @ W.T,16*np.eye(16))
opts = dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10)

def circle(q):
    return ((1-q*q)/(1+q*q), 2*q/(1+q*q))

def tangent(l,r):
    return ((1-l*r)/(1+l*r), (l+r)/(1+l*r))

def experiment(name, base, a2, reflection, print_table=False):
    base = [tuple(map(F,u)) for u in base]
    b2 = 1-a2
    assert all(x*x+y*y==1 for x,y in base)
    locked = ((0,1),(2,3))
    assert all(b2*base[i][0]*base[j][0]+a2*base[i][1]*base[j][1]==0 for i,j in locked)
    if reflection:
        canon = lambda u: min(u,tuple(-v for v in u))
        assert sorted(map(canon,base))==sorted(canon((x,-y)) for x,y in base)
    # rho <= 1/100; Lw*rho bounds the operator norm change of W when
    # |a'^2-a^2|<=rho, since every square-root denominator is >= 2 sqrt(b^2-.01).
    Lw = 1
    while 4*Lw**2*(min(a2,b2)-F(1,100)) < 1:
        Lw += 1
    models, cache = {}, {}

    def model(extra):
        if extra not in models:
            pairs = locked + tuple((i,4) for i in extra)
            I = [0]+[wi.index(e) for e in pairs]
            J = [j for j in range(16) if j not in I]
            E = W[I]
            keep = np.array([sp not in pairs for sp in supports])
            H = R[keep]
            G = np.vstack([A[keep], np.eye(16,dtype=int)])
            # Prescribed moment errors <= d_e*rho. Adding
            # sum_e chi_e(s)*delta_g_e/16 to p_s restores them exactly.
            d = np.array([1+(i<4)+(j<4) for i,j in pairs])
            geom = np.r_[abs(H[:,:4]).sum(axis=1)+Lw*abs(H).sum(axis=1),
                         np.zeros(16,dtype=int)]
            C16 = 16*geom+abs(G @ E[1:].T) @ d
            models[extra] = pairs,E,J,H,G,C16
        return models[extra]

    def vertex(z,extra):
        key = z,extra
        if key in cache:
            return cache[key]
        pairs,E,J,H,G,C16 = model(extra)
        rows = base+[z]
        mom = [F(1)]+[a2*rows[i][0]*rows[j][0]+b2*rows[i][1]*rows[j][1]
                      for i,j in pairs]
        L = math.lcm(*(v.denominator for row in rows for v in row))
        X,Y = (H @ np.array([[int(v*L) for v in row] for row in rows],dtype=object)).T
        D = a2.denominator*L*L
        nums = np.r_[a2.numerator*X*X+(a2.denominator-a2.numerator)*Y*Y,
                     np.zeros(16,dtype=object)]
        norms = np.sqrt(np.array([n/D for n in nums],dtype=float))
        fit = linprog(np.r_[np.zeros(16),-1.], A_ub=np.c_[-G,C16/16],
                      b_ub=-norms, A_eq=np.c_[E,np.zeros(len(E))],
                      b_eq=list(map(float,mom)),bounds=[(None,None)]*17,
                      method="highs-ds",options=opts)
        if not fit.success:
            raise RuntimeError(fit.message)
        result = fit.x[-1],W[J] @ fit.x[:16],mom,nums,D
        cache[key] = result
        return result

    # Endpoints and tangent intersection enclose the entire circular arc.
    # Convexly interpolating their p's dominates each retained ray norm.
    # The exempted pair moments are affine in row five. At actual unit rows,
    # (1 +/- g_ij)^2 - ||W'(u_i +/- u_j)||^2
    # = (u_i^T diag(b'^2,a'^2) u_j)^2, so those rays are covered as well.
    def exact(z,extra,rho):
        pairs,E,J,H,G,C16 = model(extra)
        score,free,mom,nums,D = vertex(z,extra)
        dm = math.lcm(*(v.denominator for v in mom))
        mi = np.array([int(v*dm) for v in mom],dtype=object)
        for bits in range(3,43):
            k = 2**bits
            q = np.array([round(F(float(v))*k) for v in free],dtype=object)
            K = 16*dm*k
            N = k*(E.T @ mi)+dm*(W[J].T @ q)
            assert np.array_equal(E @ N,16*k*mi)
            den = 16*rho.denominator*K
            lo = 16*rho.denominator*(G @ N)-K*rho.numerator*C16.astype(object)
            if min(lo)>=0 and min(D*lo**2-den**2*nums)>=0:
                return k,q.tolist()
        return None

    print("\ncenter",name,"rows",base,"a^2",a2,flush=True)
    for n in (4,12):
        grid = [F(j,n) for j in range(0 if reflection else -n,n+1)]
        arcs = []
        for l,r in zip(grid,grid[1:]):
            vertices = (circle(l),circle(r),tangent(l,r))
            choices = [x for k in range(3) for x in it.combinations(range(4),k)]
            value,extra = max((min(vertex(z,e)[0] for z in vertices),e) for e in choices)
            arcs.append((l,r,vertices,value,extra))
        v = min(x[3] for x in arcs)
        if v<1e-12:
            print("grid",n,"no positive common reserve in this construction",v,flush=True)
            continue
        rho = F(1,2**math.ceil(-math.log2(min(.01,.9*v))))
        for attempt in range(5):
            certs = {}
            for l,r,verts,_,ex in arcs:
                for z in verts:
                    if (z,ex) not in certs:
                        certs[z,ex] = exact(z,ex,rho)
            if all(c is not None for c in certs.values()):
                break
            rho /= 2
        else:
            print("exact lift unresolved",flush=True)
            continue
        print("EXACT", "all fifth angles, each of rows 1..4 within Euclidean distance",
              str(rho),"of center independently, and |a'^2-a^2| <=",str(rho),
              "grid",n,"arcs",len(arcs),"vertex certificates",len(certs),flush=True)
        if print_table and n==4:
            print("For each arc: lock 01,23 and listed (i,4); remaining Walsh moments",
                  "in degree then lex order = integer vector / k.")
            for l,r,verts,_,extra in arcs:
                print(str(l),str(r),"extra",extra,"left / right / tangent",
                      [certs[z,extra] for z in verts],flush=True)

axis = [(1,0),(0,1)]
u,v = (F(4,5),F(3,5)),(F(12,13),-F(5,13))
flip = lambda p: (p[0],-p[1])
experiment("axis + reflected",axis+[u,flip(u)],F(16,25),True,True)
experiment("axis + asymmetric",axis+[u,v],F(16,21),False)
experiment("two oblique mirror pairs",[u,v,flip(u),flip(v)],F(16,21),True)
```
