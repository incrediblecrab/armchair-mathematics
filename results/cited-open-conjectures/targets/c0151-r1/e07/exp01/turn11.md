```python
import os, time
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
from itertools import combinations, product, permutations
from fractions import Fraction
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack, hstack

# Try to close the remaining KG(9,2) window using degree THREE.
# Each nonnegative linear form l(w) can multiply a necessary inequality.
# In particular, if the hypothesis fails, every PSD trial score times
# l(w) is nonpositive. Different roots l may use different Gram trials.
start = time.monotonic()
E = list(combinations(range(9),2))
U = np.array([[int(v in e) for v in range(9)] for e in E])
I = np.eye(36,dtype=np.int64)
H = U@U.T-I
one = np.ones(36,dtype=np.int64)
anc = [E.index((2*i,2*i+1)) for i in range(4)]
bad = np.array([int(v<8 and u//2!=v//2) for u,v in E])
good = one-bad
grp = np.array([[int(good[j] and u//2==i) for i in range(4)]
                for j,(u,v) in enumerate(E)])
P = []
for flip in product((0,1), repeat=4):
    p = [(v^flip[v//2]) if v<8 else 8 for v in range(9)]
    P.append([E.index(tuple(sorted((p[u],p[v])))) for u,v in E])
P = np.array(P)
O = np.full((36,36,36),-1,dtype=np.int32)
nc = 0
for i in range(36):
    for j in range(i,36):
        for k in range(j,36):
            if O[i,j,k]<0:
                for a,b,c in permutations([i,j,k]):
                    O[P[:,a],P[:,b],P[:,c]] = nc
                nc += 1
assert np.min(O)==0
cnt = np.bincount(O.ravel())
S = 64
ds = S**4

def triple(l,Q):
    # bincount uses doubles; the absolute total in each summation is
    # checked below the exact-integer range before converting back.
    ii = np.flatnonzero(l)
    assert int(np.abs(l).sum())*int(np.abs(Q).sum()) < 2**52
    vals = (l[ii,None,None]*Q).ravel()
    return np.bincount(O[ii].ravel(),weights=vals,minlength=nc).astype(np.int64)

ts = list(I)
for i,f in enumerate(anc):
    for j,(u,v) in enumerate(E):
        if j!=f and u>=2*i:
            ts.append(I[f]-I[j])
ts += [43*bad-one,one-8*bad,one,bad,good]
T = np.unique(ts,axis=0)
tsset = set(map(tuple,T))
roots = []
for t in T:
    if tuple(t) in tsset:
        roots.append(t)
        tsset.difference_update(map(tuple,t[P]))
nr = len(roots)
roots = np.array(roots)
print("remaining cap: 1/43 <= b/n <= 1/8;",
      nc,"symmetric third moments;",nr,"conditional root types",flush=True)

init = [ds*(8*H+4*I-3)]
for special in (-1,0,1,2,3):
    L = 2*grp.copy()
    for j,(u,v) in enumerate(E):
        if bad[j]:
            for i in (u//2,v//2):
                L[j,i] = 1 if special==i else 2
    R = (4*H-L@L.T)**2
    init.append((ds//2)*(24*H-6-(2-np.outer(good,good))*R))

K = []
N = []
C = []
rows = []
seen = set()
def append(a,score=False):
    key = (bool(score),a.tobytes())
    if key in seen or not a.any():
        return
    seen.add(key)
    vals = a/(cnt*(ds if score else 1))
    norm = max(1.,np.abs(vals).max())
    K.append(csr_matrix(np.r_[vals if score else -vals,-float(score)][None,:]/norm))
    rows.append(csr_matrix(a[None,:]))
    N.append(norm)
    C.append(bool(score))

# Rooted density and incidence-failure cuts, and positivity of each
# order facet times two cell masses.
for t in roots:
    append(triple(t,283-1000*H))
    append(triple(t,3-8*H-4*I))
    for Q in init:
        append(triple(t,Q),True)
    if t.min()<0:
        ii = np.flatnonzero(t)
        occ = O[ii].reshape(len(ii),-1).T
        # Same polynomial up to symmetries gives the same row.
        occ = np.unique(occ,axis=0)
        for js in occ:
            a = np.zeros(nc,dtype=np.int64)
            np.add.at(a,js,t[ii])
            append(a)
rng = np.random.default_rng(20261211)
Aeq = csr_matrix(np.r_[np.ones(nc),0.][None,:])
print("initial LP rows",len(K),flush=True)

for it in range(70):
    if time.monotonic()-start>235:
        print("time budget at round",it,flush=True)
        break
    lp = linprog(np.r_[np.zeros(nc),1.],A_ub=vstack(K,format="csr"),
                 b_ub=np.zeros(len(K)),A_eq=Aeq,b_eq=[1.],
                 bounds=[(0,None)]*nc+[(None,None)],method="highs",
                 options={"time_limit":min(38.,max(2.,262-(time.monotonic()-start)))})
    if not lp.success:
        print("LP stopped:",lp.message,flush=True)
        break
    if lp.fun>1e-9:
        # Exact separation from zero: a convex combination of conditional
        # scores minus nonnegative cuts, positive on every simplex column.
        weights = [max(0,round(float(z)*10**13)) for z in
                   (-lp.ineqlin.marginals/np.array(N))]
        v = np.zeros(nc,dtype=object)
        sm = 0
        for m,r,s in zip(weights,rows,C):
            if m:
                v[r.indices] += (m if s else -ds*m)*r.data.astype(object)
                if s:
                    sm += m
        if sm:
            lb = min(Fraction(int(a),sm*ds*int(d)) for a,d in zip(v,cnt))
            if lb>0:
                print("EXACT: entire remaining cap excluded; minimum maximum",
                      "conditional score >=",lb,"rows",len(K),"round",it,flush=True)
                break
    Z = (lp.x[:nc]/cnt)[O]
    Y = np.tensordot(roots,Z,axes=1)
    # Separate all cubic products of three nonnegative order/cap facets.
    V = (T@Y)@T.T
    opts = np.flatnonzero(V.ravel() < -1e-8)
    if len(opts)>140:
        opts = opts[np.argpartition(V.ravel()[opts],139)[:140]]
    n0 = len(K)
    for k,i,j in zip(*np.unravel_index(opts,V.shape)):
        append(triple(roots[k],np.outer(T[i],T[j])))
    for k,t in enumerate(roots):
        M = Y[k]
        eig,vec = np.linalg.eigh(M)
        for v in vec[:,eig < -1e-7].T:
            a = np.rint(128*v).astype(int)
            if a@M@a < -1e-6:
                append(triple(t,np.outer(a,a)))
        # For a nonnegative test vector a, (a*w)^T(4H-J)(a*w)>=0.
        # This is valid for each conditional moment, including order gaps.
        Q = (4*H-1)*M
        for s in range(4):
            a = rng.random(36)
            for _ in range(4):
                for i in rng.permutation(36):
                    a[i] = np.clip(a[i]-(Q[i]@a)/max(Q[i,i],1e-12),0,1)
            g = np.rint(64*a).astype(int)
            if g@Q@g < -1e-5:
                append(triple(t,np.outer(g,g)*(4*H-1)))
        MM = np.maximum(M,0)
        if MM.max()<1e-12:
            continue
        W = MM/MM.max()
        F = U@U.T/2
        B = F.copy()
        for j in range(100):
            ev,v = np.linalg.eigh(B-W*(B-H))
            new = (v*np.maximum(ev,0))@v.T
            B,F = new+j/(j+3)*(new-F),new
        ev,v = np.linalg.eigh(F)
        g = np.rint(S*v*np.sqrt(np.maximum(ev,0))).astype(np.int64)
        R = S**2*H-g@g.T
        score = ds*(12*H-3)-16*R**2
        if np.sum(M*score)/ds > lp.fun+1e-8:
            append(triple(t,score),True)
    print("round",it,"relaxed maximum conditional score",lp.fun,
          "added",len(K)-n0,"elapsed",round(time.monotonic()-start,1),flush=True)
    if n0==len(K):
        print("relaxation stalled: not a graph counterexample",flush=True)
        break
```
