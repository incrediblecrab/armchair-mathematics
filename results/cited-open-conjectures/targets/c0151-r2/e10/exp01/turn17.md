```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import time
from itertools import combinations, product
from collections import Counter
import numpy as np
from scipy.optimize import linprog, minimize

# Finish the four incomplete three-level envelope searches. All sign tests
# accepting a cone use integer arithmetic. Mixed witnesses need not have
# the same normalization: if their positive combination is nonnegative,
# at least one of the original sufficient bounds holds at that weight.
t = 11
N = 1 << t
F = N-1
I,J = np.triu_indices(t,1)
inc = ((np.arange(N)[:,None]>>np.arange(t))&1).astype(np.int64)
S = T = np.array([0],dtype=int)
for i in range(t):
    b = 1<<i
    S,T = np.r_[S,S,S+b],np.r_[T,T+b,T+b]
ix = (S!=0)&(S!=T)&(T!=F)
S,T = S[ix],T[ix]
unit = np.eye(4,dtype=np.int64)*12

def cop(d,e,f,a,b,c):
    ok = (d>=0)&(e>=0)&(f>=0)
    ok &= ((a>=0)|(a*a<=d*e))&((b>=0)|(b*b<=d*f))&((c>=0)|(c*c<=e*f))
    two = ((a<0)&(b<0))|((a<0)&(c<0))|((b<0)&(c<0))
    free = ((a<0)&(b<0)&(d*c>=a*b))|((a<0)&(c<0)&(e*b>=a*c))|((b<0)&(c<0)&(f*a>=b*c))
    return ok & (~(two&~free) | (d*e*f+2*a*b*c-d*c*c-e*b*b-f*a*a>=0))

def one(H):
    d,e,f = (int(H[i,i]) for i in range(3))
    a,b,c = int(H[0,1]),int(H[0,2]),int(H[1,2])
    if min(d,e,f)<0 or any(z<0 and z*z>x*y for x,y,z in ((d,e,a),(d,f,b),(e,f,c))):
        return False
    if sum(z<0 for z in (a,b,c))<2:
        return True
    if (a<0 and b<0 and d*c>=a*b) or (a<0 and c<0 and e*b>=a*c) or (b<0 and c<0 and f*a>=b*c):
        return True
    return d*e*f+2*a*b*c>=d*c*c+e*b*b+f*a*a

def norm(Q):
    Q = Q//int(np.gcd.reduce(np.abs(Q.ravel())))
    sh = 11-int(np.abs(Q).max()).bit_length()
    Q = Q<<sh if sh>=0 else Q>>(-sh)
    assert int(np.abs(Q).max())<=2048 and 6*(2048*t*t)**3<2**63
    return Q

def gram(A,H,den):
    G = H@H.T
    assert int(np.abs(G).max()+den**2)<10**8
    return norm(9*den**4-16*np.maximum(G*G,(den**2*A+G)**2))

def fit(A,w,robust=False):
    w = np.maximum(w,1e-5)
    w = w/w.sum()
    u = np.sqrt(w)
    e,V = np.linalg.eigh(A*u[:,None]*u)
    H = V*np.sqrt(np.maximum(-e,0))/u[:,None]
    if robust:
        W = w[:,None]*w
        def fg(z):
            X = z.reshape(t,t)
            G = X@X.T
            Z = G+A*(G>=-.5)
            return (W*Z**2).sum(), (4*(W*Z)@X).ravel()
        H = minimize(fg,H.ravel(),jac=True,method="L-BFGS-B",
                     options={"maxiter":90,"ftol":1e-14}).x.reshape(t,t)
    return gram(A,np.rint(96*H).astype(np.int64),96)

def test(H):
    return cop(H[:,0,0],H[:,1,1],H[:,2,2],H[:,0,1],H[:,0,2],H[:,1,2])

def children(H,i,j):
    row = (H[:,i,:]+H[:,j,:])//2
    cen = (H[:,i,i]+2*H[:,i,j]+H[:,j,j])//4
    for p in (i,j):
        C = H.copy()
        C[:,p,:] = C[:,:,p] = row
        C[:,p,p] = cen
        yield p,C

def bisect(H,depth):
    if test(H).any():
        return True
    if not depth:
        return False
    plans = []
    for i,j in ((0,1),(0,2),(1,2)):
        openkids = [C for _,C in children(H,i,j) if not test(C).any()]
        if not openkids:
            return True
        plans.append(openkids)
    return all(bisect(C,depth-1) for C in min(plans,key=len))

def mix(H):
    # Solve a relaxation on rational rays, then test the resulting
    # nonnegative integer combination on the WHOLE three-dimensional cone.
    pts = np.array([(i,j,12-i-j) for i in range(13) for j in range(13-i)],dtype=float)/12
    vals = np.einsum("ni,kij,nj->nk",pts,H,pts,optimize=True)
    lo = vals.min(axis=0)
    ix = np.unique(np.r_[np.argsort(lo)[-40:],np.argmax(vals,axis=1)])
    Q = H[ix]
    x = vals[:,ix]
    for _ in range(10):
        mag = np.maximum(1,np.abs(x).max(axis=1))
        sol = linprog(np.r_[np.zeros(len(ix)),-1.],
                      A_ub=np.c_[-x/mag[:,None],np.ones(len(x))],b_ub=np.zeros(len(x)),
                      A_eq=np.r_[np.ones(len(ix)),0][None,:],b_eq=[1.],
                      bounds=[(0,None)]*len(ix)+[(None,None)],method="highs")
        if not sol.success or sol.x[-1]<-1e-9:
            break
        for den in (1000,10**6,10**9):
            c = np.rint(np.maximum(0,sol.x[:-1])*den).astype(np.int64)
            if c.any() and one(np.einsum("i,ijk->jk",c,Q)):
                return True
        M = np.einsum("i,ijk->jk",sol.x[:-1],Q)
        pts2 = []
        for K in ((0,1),(1,2),(0,2),(0,1,2)):
            try:
                y = np.linalg.solve(M[np.ix_(K,K)],np.ones(len(K)))
            except np.linalg.LinAlgError:
                continue
            if abs(y.sum())<1e-12:
                continue
            y /= y.sum()
            if min(y)>=0:
                v = np.zeros(3)
                v[list(K)] = y
                pts2.append(v)
        if not pts2:
            break
        y = min(pts2,key=lambda v:v@M@v)
        v = np.einsum("i,kij,j->k",y,Q,y)
        if np.min(np.abs(x-v).max(axis=1))<1e-8:
            break
        x = np.vstack([x,v])
    return False

def run(mask,limit):
    tic = time.monotonic()
    A = np.zeros((t,t),dtype=np.int64)
    A[I,J] = A[J,I] = [(mask>>k)&1 for k in range(len(I))]
    def color(k,cs):
        i = len(cs)
        return i==t or any(all(c!=cs[j] or not A[i,j] for j in range(i)) and color(k,cs+[c])
                           for c in range(min(k,max(cs,default=-1)+2)))
    k = next(k for k in range(5,t+1) if color(k,[]))
    pool,seen = [],set()
    live = np.arange(len(S))
    rng = np.random.default_rng(116470)
    def add(Q,screen=True):
        nonlocal live
        key = Q.tobytes()
        if key in seen:
            return
        seen.add(key)
        pool.append(Q)
        if screen and len(live):
            v = ((inc@Q)*inc).sum(axis=1)
            s,u = S[live],T[live]
            d,e,f = v[s],v[u],v[F]
            a,b,c = (d+e-v[s^u])//2,(d+f-v[F^s])//2,(e+f-v[F^u])//2
            live = live[~cop(d,e,f,a,b,c)]
    add(norm(9*k-16*(k-1)*A))
    add(fit(A,np.ones(t)))
    for K in combinations(range(t),4):
        if not all(A[i,j] for i,j in combinations(K,2)):
            continue
        choices = []
        for i in range(t):
            js = np.flatnonzero(A[i,list(K)]==0)
            assert len(js)
            opts = list(unit[js])
            if len(js)>1:
                opts.append(unit[js].sum(axis=0)//len(js))
            choices.append(opts)
        sizes = np.array([sum(not A[i,j] for j in K) for i in range(t)])
        X = np.array([s[-1] for s in choices])-3
        for a,b in product((1,2,3,4),(1,2,3,4,5,6)):
            c = np.select([sizes==2,sizes==3],[a,b],default=2)
            add(gram(A,X*c[:,None],24))
        for rows in product(*choices):
            add(gram(A,np.array(rows)-3,12))
    for _ in range(120):
        if not len(live):
            break
        j = int(rng.choice(live))
        h,v = inc[S[j]],inc[T[j]]
        for hi,mid,lo in ((64,8,1),(8,2,1),(128,32,1),(16,15,1)):
            add(fit(A,lo+(mid-lo)*v+(hi-mid)*h))
    global_count = len(S)-len(live)
    Q = np.array(pool)
    residual = []
    for j in live:
        V = inc[[S[j],T[j],F]]
        if not bisect(V@Q@V.T,6):
            residual.append(j)
    print(hex(mask),"one quadratic",global_count,"simple subdivisions",len(live)-len(residual),
          "hard cones",[(hex(int(S[j])),hex(int(T[j]))) for j in residual],flush=True)

    stats = Counter()
    failures = []
    for j in residual:
        V = inc[[S[j],T[j],F]]
        rays = V / V.sum(axis=1,keepdims=True)
        for a,b,c in ((1,1,.05),(2,1,.005),(1,2,.005),(1,1,1),(1,4,1),
                      (4,1,1),(.1,1,.05),(1,.1,.05),(.01,1,.002),(1,.01,.002)):
            w = np.array([a,b,c])@rays
            add(fit(A,w,True),False)
        H = V@np.array(pool)@V.T
        def close(H,depth):
            if test(H).any():
                return True
            if mix(H):
                stats["mixture nodes"] += 1
                return True
            if depth==12 or time.monotonic()-tic>limit:
                return False
            plans = []
            for i,j in ((0,1),(0,2),(1,2)):
                kids = [C for _,C in children(H,i,j) if not test(C).any()]
                if not kids:
                    return True
                # A child not satisfying its parent test with any Gram is
                # ranked by how far its worst sampled quadratic is from zero.
                pts = np.array([[1.,0,0],[0,1,0],[0,0,1],[.5,.5,0],[.5,0,.5],
                                [0,.5,.5],[1/3,1/3,1/3]])
                v = min(float(np.einsum("ni,kij,nj->nk",pts,C,pts).min(axis=0).max())
                        for C in kids)
                plans.append((len(kids),-v,kids))
            return all(close(C,depth+1) for C in min(plans,key=lambda z:z[:2])[2])
        if close(H,0):
            stats["hard cones closed"] += 1
        else:
            failures.append((hex(int(S[j])),hex(int(T[j]))))
    print("order 11",hex(mask),"all-subgraph three-level cones certified",
          len(S)-len(failures),"/",len(S),dict(stats),"unproved",failures,
          "seconds",round(time.monotonic()-tic,2),flush=True)

for m in (0x7d6fff868dcdf7,0x73b7ff86cdad77,0x3fdbffc74ced77,0x3bdbffc74ced5f):
    run(m,61)
```
