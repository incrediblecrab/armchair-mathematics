```python
import os, time
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from itertools import combinations, product
from fractions import Fraction as F
from collections import deque
from scipy.optimize import linprog, minimize
from scipy.sparse import csr_matrix

# Return to the smaller quadratic lift. Bisect the remaining bad-mass
# interval and impose BOTH endpoints, including (b-l*n)(r*n-b)>=0.
# Use several alternative matchings, not only the greedy one, for PSD
# witnesses. The greedy matching is needed only for the domain cuts.
start = time.monotonic()
E = list(combinations(range(9),2))
ei = {e:i for i,e in enumerate(E)}
I = np.eye(36,dtype=np.int64)
U = np.array([[int(v in e) for v in range(9)] for e in E])
H = U@U.T-I
one = np.ones(36,dtype=np.int64)
anc = [ei[(2*i,2*i+1)] for i in range(4)]
bad = np.array([int(v<8 and u//2!=v//2) for u,v in E])
P = []
for flip in product((0,1),repeat=4):
    p = [(v^flip[v//2]) if v<8 else 8 for v in range(9)]
    P.append([ei[tuple(sorted((p[u],p[v])))] for u,v in E])
P = np.array(P)
O = np.full((36,36),-1,dtype=int)
nc = 0
for i,j in zip(*np.triu_indices(36)):
    if O[i,j]<0:
        u,v = P[:,i],P[:,j]
        O[u,v] = O[v,u] = nc
        nc += 1
cnt = np.bincount(O.ravel())
def row(Q):
    a = np.zeros(nc,dtype=np.int64)
    np.add.at(a,O.ravel(),Q.ravel())
    return a
def unique(R):
    return np.unique(np.array(R,dtype=np.int64),axis=0)

T = list(I)
for i,f in enumerate(anc):
    for j,(u,v) in enumerate(E):
        if j!=f and u>=2*i:
            T.append(I[f]-I[j])
T = unique(T)
cuts = {}
scores = {}
def put(lib,a):
    lib[a.tobytes()] = a

for i,x in enumerate(T):
    for y in T[i:]:
        put(cuts,row(np.outer(x,y)))
put(cuts,row(3-8*H-4*I))
put(cuts,row(283-1000*H))
for m in range(1,512):
    a = np.array([int((m>>u)&(m>>v)&1) for u,v in E])
    if a.any():
        put(cuts,row(np.outer(a,a)*((m.bit_count()//2)*H-1)))

S = 128
ds = S**4
put(scores,ds*row(8*H+4*I-3))
def matchings(V):
    if not V:
        yield ()
    else:
        u = V[0]
        for j in range(1,len(V)):
            for rem in matchings(V[1:j]+V[j+1:]):
                yield (ei[(u,V[j])],)+rem
seen = set()
models = []
for h in range(9):
    for ma in matchings([v for v in range(9) if v!=h]):
        if ma in seen:
            continue
        seen.update(tuple(sorted(p[list(ma)])) for p in P)
        group = np.array([[int(j==f or (h in e and bool(set(e)&set(E[f]))))
                           for f in ma] for j,e in enumerate(E)])
        good = group.sum(axis=1)
        touch = (H[:,ma]).copy()
        L = np.where(good[:,None],group,touch)
        B = np.flatnonzero(1-good)
        G = np.flatnonzero(good)
        models.append((ma,G,B,group[G],L,np.outer(good,good)))
assert any(list(m[0])==anc for m in models)
def modelscore(model,L,BB=None):
    ma,G,B,gg,_,both = model
    L = np.rint(S*L).astype(np.int64)
    R = S*S*H-L@L.T
    if BB is not None:
        BB = np.rint(S*BB).astype(np.int64)
        R[np.ix_(B,B)] -= BB@BB.T
    # In the good block the residual is complete multipartite on the
    # spokes, so its negative energy is at most half the squared norm.
    # A PSD correction confined to that block leaves every other entry
    # unchanged. Independently, BB BB^T is a PSD correction on bad cells.
    return row(ds*(12*H-3)-(16-8*both)*R**2)

for m in models:
    ma,G,B,gg,L,_ = m
    for t in (0.5,0.75,1.):
        V = L.astype(float)
        V[B] *= t
        put(scores,modelscore(m,V))

def fitmodel(m,Z):
    ma,G,B,gg,L,_ = m
    W = Z[np.ix_(B,G)]
    V = Z[np.ix_(B,B)]
    C = H[np.ix_(B,G)]
    D = H[np.ix_(B,B)]
    den = W@gg
    X = np.divide((W*C)@gg,den,out=L[B].astype(float)*.75,where=den>1e-14)
    val,U0 = np.linalg.eigh(D-X@X.T)
    A = U0*np.sqrt(np.maximum(val,0))
    def fun(z):
        X,A = z[:96].reshape(24,4),z[96:].reshape(24,24)
        R = X@gg.T-C
        N = X@X.T+A@A.T-D
        WR,VN = W*R,V*N
        return (2*np.sum(WR*R)+np.sum(VN*N),
                4*np.r_[(WR@gg+VN@X).ravel(),(VN@A).ravel()])
    sol = minimize(fun,np.r_[X.ravel(),A.ravel()],jac=True,method="L-BFGS-B",
                   options={"maxiter":85,"ftol":1e-13,"gtol":1e-9})
    X,A = sol.x[:96].reshape(24,4),sol.x[96:].reshape(24,24)
    L = L.astype(float)
    L[B] = X
    return modelscore(m,L,A)

rng = np.random.default_rng(20261212)
def cap(l,r,budget):
    left = l.denominator*bad-l.numerator*one
    right = r.numerator*one-r.denominator*bad
    local = [row(np.outer(t,c)) for t in T for c in (left,right)]
    local.append(row(np.outer(left,right)))
    for it in range(budget):
        if time.monotonic()-start>243:
            return False
        C = unique(list(cuts.values())+local)
        A = np.array(list(scores.values()))
        ns = len(A)
        K = np.vstack((A/(ds*cnt),-C/cnt))
        norm = np.maximum(1.,np.max(np.abs(K),axis=1))
        M = np.c_[K,np.r_[-np.ones(ns),np.zeros(len(C))]]/norm[:,None]
        lp = linprog(np.r_[np.zeros(nc),1.],A_ub=csr_matrix(M),
                     b_ub=np.zeros(len(K)),A_eq=[np.r_[np.ones(nc),0.]],b_eq=[1.],
                     bounds=[(0,None)]*nc+[(None,None)],method="highs",
                     options={"time_limit":12.})
        if not lp.success:
            print("LP stopped, no certificate:",lp.message,flush=True)
            return False
        if lp.fun>1e-9:
            mu = [max(0,round(float(z)*10**12)) for z in -lp.ineqlin.marginals/norm]
            sm = sum(mu[:ns])
            if sm:
                ids = np.flatnonzero(mu[:ns])
                jj = np.flatnonzero(mu[ns:])
                v = np.array([mu[i] for i in ids],object)@A[ids]
                if len(jj):
                    v -= ds*(np.array([mu[ns+i] for i in jj],object)@C[jj])
                lb = min(F(int(a),sm*ds*int(d)) for a,d in zip(v,cnt))
                if lb>0:
                    print("EXACT cap",l,r,"minimum maximum trial score >=",lb,
                          "round",it,"elapsed",round(time.monotonic()-start,1),flush=True)
                    return True
        Z = (lp.x[:nc]/cnt)[O]
        val,vec = np.linalg.eigh(Z)
        for u in vec[:,val < -1e-8].T:
            g = np.rint(256*u).astype(int)
            put(cuts,row(np.outer(g,g)))
        Q = (4*H-1)*Z
        for a in list(np.eye(36))+[rng.random(36) for _ in range(6)]:
            x = a.copy()
            for j in range(4):
                for i in rng.permutation(36):
                    x[i] = np.clip(x[i]-(Q[i]@x)/max(Q[i,i],1e-13),0,1)
            g = np.rint(128*x).astype(int)
            if g@Q@g < -1e-7:
                put(cuts,row(np.outer(g,g)*(4*H-1)))
        # The best fixed matching need not be the best fitted matching.
        # Rank cheaply by the minimum mixed error; always fit the greedy one.
        ranks = []
        for j,m in enumerate(models):
            ma,G,B,gg,L,both = m
            W = Z[np.ix_(B,G)]
            D = W@gg
            V = (W*H[np.ix_(B,G)])@gg
            mix = np.sum(V-np.divide(V**2,D,out=np.zeros_like(V),where=D>0))
            R = H[np.ix_(G,G)]-gg@gg.T
            ranks.append(2*mix+.5*np.sum(Z[np.ix_(G,G)]*R**2))
        ix = set(np.argsort(ranks)[:5]) | {j for j,m in enumerate(models) if list(m[0])==anc}
        for j in sorted(ix):
            put(scores,fitmodel(models[j],Z))
        W = Z/Z.max()
        B = U@U.T/2
        Y = B.copy()
        for j in range(220):
            ev,v = np.linalg.eigh(Y-W*(Y-H))
            new = (v*np.maximum(ev,0))@v.T
            Y,B = new+j/(j+3)*(new-B),new
        ev,v = np.linalg.eigh(B)
        g = np.rint(S*v*np.sqrt(np.maximum(ev,0))).astype(np.int64)
        put(scores,row(ds*(12*H-3)-16*(S*S*H-g@g.T)**2))
        if it%8==0:
            print("cap",l,r,"round",it,"relaxed",round(lp.fun,8),flush=True)
    return False

todo = deque([(F(1,43),F(1,8),0)])
passed,open_caps = [],[]
print("inequivalent matchings:",len(models),"initial scores:",len(scores),flush=True)
while todo and time.monotonic()-start<242:
    l,r,d = todo.popleft()
    if cap(l,r,16 if d==0 else 12):
        passed.append((l,r))
    elif d>=4 or time.monotonic()-start>=242:
        open_caps.append((l,r))
    else:
        # Split in reciprocal coordinates, finer near zero deficit.
        mid = 2*l*r/(l+r)
        todo.extend([(l,mid,d+1),(mid,r,d+1)])
print("certified intervals:",sorted(passed))
print("unresolved intervals:",sorted(open_caps+[(l,r) for l,r,_ in todo]))
```
