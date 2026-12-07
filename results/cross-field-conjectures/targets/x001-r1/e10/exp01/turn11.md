```python
import os
for env in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[env] = "1"

import math, time, itertools
from fractions import Fraction as F
import numpy as np
from scipy import sparse
from scipy.optimize import linprog

# Resolve the two marginal cases from turns 9–10. Correct the LP weights
# themselves: the correction may reclaim previously allocated mass.
start = time.monotonic()
H, T = 1 << 56, 1 << 104

def sqrtbox(x, y):
    t = math.isqrt(T*T*x//y)
    return F(t,T), F(t+int(t*t*y != T*T*x),T)

def mul(x,y):
    a = [i*j for i in x for j in y]
    return min(a),max(a)

def times(t,x):
    return min(t*x[0],t*x[1]),max(t*x[0],t*x[1])

def plus(x,y):
    return x[0]+y[0],x[1]+y[1]

def settings(A,B,fs,closed):
    U,V = [],[]
    g = A*A+B*B
    W = [sqrtbox(A*A,g),sqrtbox(B*B,g)]
    for i,j in fs:
        p,q = (i,j),(-j,i)
        h = i*i+j*j
        x,y = A*A*i*i+B*B*j*j,A*A*j*j+B*B*i*i
        for sg in (1,-1):
            U.append([plus(times(F(p[l],h),sqrtbox(x,g)),
                           times(F(sg*q[l],h),sqrtbox(y,g))) for l in range(2)])
        for v,z in ((p,x),(q,y)):
            V.append([times(s*t,sqrtbox(1,z)) for s,t in zip((A,B),v)])
    if closed:
        U = V = U+V
    lo,hi = [],[]
    for u in U:
        for v in V:
            l,r = plus(*[mul(w,mul(i,j)) for w,i,j in zip(W,u,v)])
            lo.append(math.floor(l*T)); hi.append(math.ceil(r*T))
    return lo,hi,np.array([[float((x+y)/2) for x,y in u] for u in U])

def elementary(lo,hi,Q):
    n = math.isqrt(len(Q))
    il = np.array([v//(T//H) for v in lo],np.int64)
    ih = np.array([-((-v)//(T//H)) for v in hi],np.int64)
    pair = list(itertools.combinations(range(n),2))
    j = np.array([[n*i+a,n*i+b,n*l+a,n*l+b] for i,l in pair for a,b in pair])
    lower = upper = F(10**20)
    active = None
    def scan(j,s,rhs):
        nonlocal lower,upper,active
        budget = 2*rhs-Q[j]@s
        l = 2*(np.where(s>0,il[j],ih[j])@s)-H*(2*rhs-budget)
        u = 2*(np.where(s>0,ih[j],il[j])@s)-H*(2*rhs-budget)
        for b in np.unique(budget):
            if b<=0:
                continue
            idx = np.flatnonzero(budget==b)
            d = int(u[idx].max())
            if d>0:
                lower = min(lower,F(H*int(b),d))
            t = idx[np.argmax(l[idx])]
            if l[t]>0 and F(H*int(b),int(l[t]))<upper:
                upper = F(H*int(b),int(l[t]))
                active = j[t].tolist(),s.tolist()
    for a in (-1,1):
        scan(np.arange(n*n)[:,None],np.array([a]),1)
    for s in itertools.product((-1,1),repeat=4):
        if math.prod(s)==-1:
            scan(j,np.array(s),2)
    return lower,upper,active

def signs(ids,n):
    return (1-2*((np.asarray(ids)[:,None]>>np.arange(n))&1)).astype(np.int8)

def solve(A,B,fs,closed):
    lo,hi,rows = settings(A,B,fs,closed)
    n = len(rows)
    k = n//2
    perm = np.r_[k:n,0:k] if closed else np.arange(n)
    Q = np.kron(np.eye(k,dtype=np.int64),[[1,1],[1,-1]])[:,perm].ravel()
    keep = np.triu(np.ones((n,n),bool)) if closed else np.ones((n,n),bool)
    jj = 2*np.arange(k//2 if closed else k)+1
    keep[jj,perm[jj]] = False
    keep = keep.ravel()
    c = np.array([(l+h-T*int(q))/(2*T) for l,h,q in zip(lo,hi,Q)])[keep]
    el,eu,active = elementary(lo,hi,Q)
    print("ELEMENTARY",n,A,B,"closed",closed,"margin *2^48",
          [math.floor((el-1)*2**48),math.ceil((eu-1)*2**48)],"cut",active,flush=True)

    S = signs(np.arange(1<<(n-1)),n)
    Sf = S.astype(float)
    equal = S[:,::2]==S[:,1::2]
    def price(D,integer=False):
        f = (S if integer else Sf)@D[:,perm]
        return np.where(equal,S[:,::2]*f[:,::2]+abs(f[:,1::2]),
                              S[:,::2]*f[:,1::2]+abs(f[:,::2])).sum(axis=1)
    def dual(v):
        D = np.zeros(n*n)
        D[keep] = v
        D = D.reshape(n,n)
        return (D+D.T)/2 if closed else D
    def checksep(D):
        dn = abs(D).max()
        if dn==0:
            return
        for den in (16,256,65536,1<<26):
            J = np.rint(D/dn*den).astype(np.int64)
            gamma = int(price(J,True).max())
            gap = F(sum(int(a)*(l if a>=0 else h) for a,l,h in zip(J.ravel(),lo,hi)),T)-gamma
            if gap>0:
                K = max(0,(int(abs(J).sum())-gamma)//4)+1
                M = J+K*Q.reshape(n,n)
                beta = int(abs(S.astype(np.int64)@M).sum(axis=1).max())
                assert beta==gamma+2*k*K
                print("EXACT SEPARATION",fs,closed,A,B,"gamma",gamma,"beta",beta,
                      "projected excess >=",gap,"M",M.tolist(),flush=True)
                raise SystemExit

    ang = np.arctan2(rows[:,1],rows[:,0])
    cuts = np.sort((ang+np.pi/2)%np.pi)
    mid = (cuts+np.r_[cuts[1:],cuts[0]+np.pi])/2
    ss = np.where(np.cos(mid[:,None]-ang)>0,1,-1)
    pool = {tuple(v*v[-1]) for v in ss}
    if not closed:
        pool = set(map(tuple,S))
    opt = dict(time_limit=12.,primal_feasibility_tolerance=1e-10,
               dual_feasibility_tolerance=1e-10)
    for it in range(25):
        if time.monotonic()-start>265:
            return
        ss = np.array(sorted(pool),np.int8)
        G = len(ss)
        P = np.zeros((G,k+1,n,n),np.int8)
        for h,s in enumerate(ss):
            eq = s[::2]==s[1::2]
            fix = perm[2*np.arange(k)+(~eq)]
            free = perm[2*np.arange(k)+eq]
            P[h,0][:,fix] = np.outer(s,s[::2])
            for l,j in enumerate(free):
                P[h,l+1,:,j] = s
        P = P+P.transpose(0,1,3,2) if closed else 2*P
        P = P.reshape(G,k+1,-1)
        X = P[:,:,keep].astype(float)/2
        X[:,0,:] -= Q[keep]/2
        X = sparse.csc_matrix(X.reshape(G*(k+1),-1).T)
        block = np.zeros((2*k,k+1))
        block[:,0] = -1
        block[:k,1:] = np.eye(k)
        block[k:,1:] = -np.eye(k)
        I = sparse.kron(sparse.eye(G),block,format="csc")
        cost = np.zeros(G*(k+1))
        cost[::k+1] = 1
        ine = sparse.vstack([np.r_[0.,cost][None,:],
                             sparse.hstack([sparse.csc_matrix((2*k*G,1)),I])],format="csc")
        r = linprog(np.r_[-1.,cost*0],A_ub=ine,b_ub=np.r_[1.,np.zeros(2*k*G)],
                    A_eq=sparse.hstack([-c[:,None],X]),b_eq=np.zeros(len(c)),
                    bounds=[(0,None)]+([(0,None)]+[(None,None)]*k)*G,
                    method="highs-ds",options=opt)
        if not r.success:
            print("LP stopped",r.message,flush=True)
            return
        ell = r.x[0]
        D = dual(r.eqlin.marginals)
        dirs = [(D,-r.ineqlin.marginals[0])]
        if ell>0.999999:
            w = r.x[1:].reshape(G,k+1)/ell
            atom = np.rint(H*w).astype(np.int64)
            def clip():
                atom[:,0] = np.maximum(0,atom[:,0])
                atom[:,1:] = np.clip(atom[:,1:],-atom[:,:1],atom[:,:1])
            clip()
            for sh in (0,12,22,32):
                mass = int(atom[:,0].sum())
                assert mass<2*H
                z = atom.ravel()@P.reshape(G*(k+1),-1).astype(np.int64)-mass*Q
                a = [2*l-T*int(q)-(T//H)*int(v) for l,q,v in zip(lo,Q,z)]
                b = [2*h-T*int(q)-(T//H)*int(v) for h,q,v in zip(hi,Q,z)]
                err = max(max(map(abs,a)),max(map(abs,b)))
                reserve = 1-F(mass,H)-F(n*n*err,T)
                if reserve>0:
                    print("EXACT LOCAL",n,A,B,"closed",closed,"round",it,
                          "last correction exponent",last if sh else None,
                          "radial excess *2^52 >=",math.floor(2**52*reserve/(1-reserve)),
                          "positive groups",np.count_nonzero(atom[:,0]),flush=True)
                    return
                step = 1 << (sh if sh else 8)
                # Solve in increment coordinates: old mass may move between
                # groups. Exact dyadic subtraction precedes conversion to float.
                dst = np.array([(l+h)*step/(4*T) for l,h in zip(a,b)])[keep]
                iub = np.column_stack((atom[:,:1]-atom[:,1:],
                                       atom[:,:1]+atom[:,1:])).ravel().astype(float)*(step/H)
                rr = linprog(cost,A_ub=I,b_ub=iub,A_eq=X,b_eq=dst,
                             bounds=(None,None),method="highs-ds",options=opt)
                if not rr.success:
                    break
                dirs.append((dual(rr.eqlin.marginals),1.))
                atom += np.rint((H/step)*rr.x).astype(np.int64).reshape(G,k+1)
                clip()
                last = int(math.log2(step))
        old = len(pool)
        for D,cap in dirs:
            val = price(D)
            cap += (D.ravel()@Q)/2
            cval = sum(float(a)*(l+h)/(2*T) for a,l,h in zip(D.ravel(),lo,hi))
            if cval>val.max()-2e-10:
                checksep(D)
            mask = np.flatnonzero(val>cap+1e-12)
            count = 0
            for j in mask[np.argsort(-val[mask],kind="stable")]:
                st = tuple(S[j])
                if st not in pool:
                    pool.add(st)
                    count += 1
                    if count==n:
                        break
        if len(pool)==old:
            print("UNRESOLVED",n,A,B,closed,"restricted radius",ell,flush=True)
            return

base = [(1,0),(12,5),(5,12),(21,20)]
solve(32,1,[(45,28),(21,20),(20,21),(65,72)],False)
for A in (32,64,128,256,512):
    if time.monotonic()-start>260:
        break
    solve(A,1,base,True)
```
