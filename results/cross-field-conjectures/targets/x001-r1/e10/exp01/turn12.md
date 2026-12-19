```python
import os
for env in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[env] = "1"

import math, time
from fractions import Fraction as F
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Resolve the remaining transpose-closed case without the 56-bit weight floor.
# Also identify the elementary cut responsible for its very small radial margin.
start = time.monotonic()
H, T = 1 << 100, 1 << 132
fs = [(1,0),(12,5),(5,12),(21,20)]
n, k = 16, 8
perm = np.r_[8:16,0:8]
Q = np.kron(np.eye(k,dtype=int),[[1,1],[1,-1]])[:,perm].ravel()
keep = np.triu(np.ones((n,n),bool))
keep[[1,3,5,7],[9,11,13,15]] = False
keep = keep.ravel()
S = (1-2*((np.arange(1<<15)[:,None]>>np.arange(n))&1)).astype(np.int8)
Sf = S.astype(float)
eq = S[:,::2]==S[:,1::2]
opt = dict(time_limit=14.,primal_feasibility_tolerance=1e-10,
           dual_feasibility_tolerance=1e-10)
rng = np.random.default_rng(1221)

def sq(x,y):
    u = math.isqrt(T*T*x//y)
    return F(u,T),F(u+int(u*u*y!=T*T*x),T)

def mul(x,y):
    v = [a*b for a in x for b in y]
    return min(v),max(v)

def sc(a,x):
    return min(a*x[0],a*x[1]),max(a*x[0],a*x[1])

def add(x,y):
    return x[0]+y[0],x[1]+y[1]

def target(A):
    g = A*A+1
    U,V = [],[]
    for i,j in fs:
        p,q = (i,j),(-j,i)
        h = i*i+j*j
        x,y = A*A*i*i+j*j,A*A*j*j+i*i
        for e in (1,-1):
            U.append([add(sc(F(p[l],h),sq(x,g)),sc(F(e*q[l],h),sq(y,g)))
                      for l in range(2)])
        for v,z in ((p,x),(q,y)):
            V.append([sc(A*v[0],sq(1,z)),sc(v[1],sq(1,z))])
    G = U+V
    W = [sq(A*A,g),sq(1,g)]
    cb = [add(*[mul(w,mul(i,j)) for w,i,j in zip(W,u,v)]) for u in G for v in G]
    lo = [math.floor(a*T) for a,b in cb]
    hi = [math.ceil(b*T) for a,b in cb]
    return G,lo,hi

def price(D):
    f = Sf@D[:,perm]
    return np.where(eq,S[:,::2]*f[:,::2]+abs(f[:,1::2]),
                       S[:,::2]*f[:,1::2]+abs(f[:,::2])).sum(axis=1)

def dual(v):
    D = np.zeros(n*n)
    D[keep] = v
    D = D.reshape(n,n)
    return (D+D.T)/2

def mint(fac,x):
    return np.array([round(fac*float(z)) for z in x.ravel()],dtype=object).reshape(x.shape)

def run(A,previous):
    G,lo,hi = target(A)
    # Replace the fourth block's Y=c*p-d*q row by the exact axial row e1.
    # CHSH deficit = (1 - <Wp,Wq>/(cd))*(1 - Y_x).
    # Y_y/z -> -cot(2 theta), z=A^-2; the prefactor tends to 2.
    # Its radial budget at Q/2 is 1, so the limiting scaled excess is cot^2(2 theta).
    lower = F(2*T-hi[110]-hi[111]-hi[142]+lo[143],T)
    upper = F(2*T-lo[110]-lo[111]-lo[142]+hi[143],T)
    cap = upper/(1-upper)
    limit = F((21**2-20**2)**2,(2*21*20)**2)
    print("A",A,"elementary radial excess times A^4, enclosure in 1e-12 units",
          math.floor(10**12*A**4*lower/(1-lower)),math.ceil(10**12*A**4*cap),
          "exact limit",limit,flush=True)
    c = np.array([(l+h-T*int(q))/(2*T) for l,h,q in zip(lo,hi,Q)])[keep]
    G = np.array([[float((a+b)/2) for a,b in u] for u in G])
    ang = np.arctan2(G[:,1],G[:,0])
    cuts = np.sort((ang+np.pi/2)%np.pi)
    mid = (cuts+np.r_[cuts[1:],cuts[0]+np.pi])/2
    ss = np.where(np.cos(mid[:,None]-ang)>0,1,-1)
    pool = {tuple(v*v[-1]) for v in ss}|previous
    best = F(-1)
    for it in range(21):
        if time.monotonic()-start>257:
            break
        keys = np.array(sorted(pool),np.int8)
        ng = len(keys)
        P = np.zeros((ng,k+1,n,n),np.int8)
        for j,s in enumerate(keys):
            equal = s[::2]==s[1::2]
            fix = perm[2*np.arange(k)+(~equal)]
            free = perm[2*np.arange(k)+equal]
            P[j,0][:,fix] = np.outer(s,s[::2])
            for l,ix in enumerate(free):
                P[j,1+l,:,ix] = s
        P = (P+P.transpose(0,1,3,2)).reshape(ng,k+1,-1)
        X = P[:,:,keep].astype(float)/2
        X[:,0,:] -= Q[keep]/2
        X = sparse.csc_matrix(X.reshape(ng*(k+1),-1).T)
        block = np.column_stack([-np.ones(2*k),np.vstack([np.eye(k),-np.eye(k)])])
        I = sparse.kron(sparse.eye(ng),block,format="csc")
        cost = np.zeros(ng*(k+1))
        cost[::k+1] = 1
        ine = sparse.vstack([np.r_[0.,cost][None,:],
            sparse.hstack([sparse.csc_matrix((2*k*ng,1)),I])],format="csc")
        r = linprog(np.r_[-1.,cost*0],A_ub=ine,b_ub=np.r_[1.,np.zeros(2*k*ng)],
                    A_eq=sparse.hstack([-c[:,None],X]),b_eq=np.zeros(len(c)),
                    bounds=[(0,None)]+([(0,None)]+[(None,None)]*k)*ng,
                    method="highs-ds",options=opt)
        if not r.success:
            print("LP stopped",r.message,flush=True)
            break
        dirs = [(dual(r.eqlin.marginals),-r.ineqlin.marginals[0])]
        if r.x[0]>.999999:
            atom = mint(H,r.x[1:].reshape(ng,k+1)/r.x[0])
            for sh in (8,16,24,34,42,48):
                atom[:,0] = np.maximum(0,atom[:,0])
                atom[:,1:] = np.clip(atom[:,1:],-atom[:,:1],atom[:,:1])
                mass = sum(atom[:,0])
                idx = np.flatnonzero(atom.ravel())
                z = atom.ravel()[idx]@P.reshape(-1,n*n)[idx].astype(object)-mass*Q.astype(object)
                a = [2*l-T*int(q)-(T//H)*v for l,q,v in zip(lo,Q,z)]
                b = [2*h-T*int(q)-(T//H)*v for h,q,v in zip(hi,Q,z)]
                res = 1-F(mass,H)-F(n*n*max(max(map(abs,a)),max(map(abs,b))),T)
                best = max(best,res)
                if res>0:
                    radial = res/(1-res)
                    assert radial<=cap
                    print("EXACT LOCAL",A,"radial excess times 2^80 between",
                          math.floor(radial*2**80),math.ceil(cap*2**80),
                          "groups",np.count_nonzero(atom[:,0]),"round",it,flush=True)
                    return set(map(tuple,keys[atom[:,0]>0]))
                step = 1<<sh
                dst = np.array([(l+h)*step/(4*T) for l,h in zip(a,b)])[keep]
                iub = np.column_stack((atom[:,:1]-atom[:,1:],
                                       atom[:,:1]+atom[:,1:])).ravel().astype(float)*(step/H)
                rr = linprog(cost,A_ub=I,b_ub=iub,A_eq=X,b_eq=dst,
                             bounds=(None,None),method="highs-ds",options=opt)
                if not rr.success:
                    break
                dirs.append((dual(rr.eqlin.marginals),1.))
                atom += mint(H//step,rr.x.reshape(ng,k+1))
        old = len(pool)
        for D,level in dirs:
            val = price(D)
            level += (D.ravel()@Q)/2
            ids = np.flatnonzero(val>level+1e-12)
            if len(ids):
                order = np.lexsort((rng.random(len(ids)),-np.round(val[ids],12)))
                count = 0
                for i in ids[order]:
                    t = tuple(S[i])
                    if t not in pool:
                        pool.add(t)
                        count += 1
                        if count==12:
                            break
        if len(pool)==old:
            D = dirs[-1][0]
            val = price(D)
            ids = np.flatnonzero(val>=val.max()-2e-9)
            for i in rng.permutation(ids):
                pool.add(tuple(S[i]))
                if len(pool)>=old+20:
                    break
            if len(pool)==old:
                break
    print("UNRESOLVED",A,"best signed reserve numerator /2^80",math.floor(best*2**80),flush=True)
    return pool

prev = set()
for A in (512,1024,2048):
    if time.monotonic()-start>257:
        break
    prev = run(A,prev)
```
