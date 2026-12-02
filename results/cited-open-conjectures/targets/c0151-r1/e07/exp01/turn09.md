```python
import os
for k in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[k] = "1"

import numpy as np
from itertools import combinations, product
from fractions import Fraction as F
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# Cover the full KG(9,2) weight simplex by choosing successively the
# heaviest edge disjoint from previous anchors. Relabel these 01,23,45,67.
# No regularity, support size, or two-level restriction is imposed.
E = list(combinations(range(9),2))
U = np.array([[int(v in e) for v in range(9)] for e in E])
H = U @ U.T - np.eye(36,dtype=int)
I = np.eye(36,dtype=int)
one = np.ones(36,dtype=int)
J = np.outer(one,one)
anchors = [E.index((2*i,2*i+1)) for i in range(4)]
bad = np.array([int(v<8 and u//2 != v//2) for u,v in E])
good = one-bad
group = np.array([[int(good[j] and e[0]//2==i) for i in range(4)]
                  for j,e in enumerate(E)])
spokes = group.copy()
spokes[anchors] = 0

# Lift w w^T and average under the 16 swaps fixing the ordered matching.
perm = []
for flip in product((0,1), repeat=4):
    p = [(v^flip[v//2]) if v<8 else 8 for v in range(9)]
    perm.append([E.index(tuple(sorted((p[u],p[v])))) for u,v in E])
perm = np.array(perm)
O = np.full((36,36),-1)
nc = 0
for i,j in zip(*np.triu_indices(36)):
    if O[i,j]<0:
        u,v = perm[:,i],perm[:,j]
        O[u,v] = O[v,u] = nc
        nc += 1
cnt = np.bincount(O.ravel())
def row(Q):
    a = np.zeros(nc,dtype=np.int64)
    np.add.at(a,O.ravel(),Q.ravel())
    return a
def unique(rows):
    return np.unique(np.array(rows,dtype=np.int64),axis=0)

T = list(I)
for i,f in enumerate(anchors):
    for j,(u,v) in enumerate(E):
        if j!=f and u>=2*i:
            T.append(I[f]-I[j])
T = unique(T)
# Any bad mass will be considered; start with explicit caps bounded
# away from the zero-deficit faces. All subsequent inequalities are
# integer rows nonnegative for a genuine lifted point in the cap.
base = [row(np.outer(x,y)) for i,x in enumerate(T) for y in T[i:]]
base += [row(3*J-8*H-4*I), row(283*J-1000*H)]
# The first cut assumes failure of the incidence witness, the second is
# necessary by the cubic cutoff from turn 8 (h* < 283/1000).
for mask in range(1,512):
    V = [v for v in range(9) if mask>>v&1]
    if len(V)<2:
        continue
    a = np.array([int(u in V and v in V) for u,v in E])
    base.append(row(np.outer(a,a)*((len(V)//2)*H-J)))
base = unique(base)

# Common score scale: 16*(3D/4 - PSD approximation error).
scale = 64
ds = scale**4
ini = [ds*row(8*H+4*I-3*J)]
for special in (-1,0,1,2,3):
    L = 2*group.copy()
    for j,(u,v) in enumerate(E):
        if bad[j]:
            for i in (u//2,v//2):
                L[j,i] = 1 if special==i else 2
    R4 = 4*H-L@L.T
    # The good-good residual is complete multipartite on the spokes,
    # hence has negative energy <= half its squared Frobenius norm.
    # Adding its weighted positive part to the good principal block of
    # the Gram trial does not change the mixed or bad-bad errors.
    A2 = 2*R4**2
    A2 -= np.outer(good,good)*R4**2
    ini.append((ds//2)*row(24*H-6*J-A2))
scores0 = unique(ini)
rng = np.random.default_rng(20261209)

def solve_cap(den):
    # b >= 1/den of total mass. Include every product of this linear
    # inequality with the greedy ordering inequalities.
    c = den*bad-one
    cuts = list(unique(list(base)+[row(np.outer(t,c)) for t in T]))
    scores = list(scores0)
    for it in range(46):
        C = np.array(cuts)
        S = np.array(scores)
        K = np.vstack((S/(cnt*ds),-C/cnt))
        norm = np.maximum(1,np.max(np.abs(K),axis=1))
        ns = len(S)
        mat = np.c_[K,np.r_[-np.ones(ns),np.zeros(len(C))]]/norm[:,None]
        lp = linprog(np.r_[np.zeros(nc),1.], A_ub=csr_matrix(mat),
                     b_ub=np.zeros(len(K)),A_eq=[np.r_[np.ones(nc),0.]],
                     b_eq=[1.],bounds=[(0,None)]*nc+[(None,None)],method="highs")
        if not lp.success:
            print("cap",den,"LP status",lp.message,flush=True)
            return
        if lp.fun>1e-8:
            # Exact Farkas replay: alpha is a convex combination of
            # scores, mu nonnegative coefficients of known nonnegative
            # rows; check the residual coefficient in every orbit.
            mult = -lp.ineqlin.marginals/norm
            m = [max(0,round(float(z)*10**12)) for z in mult]
            sm = sum(m[:ns])
            if sm:
                v = np.array(m[:ns],dtype=object)@S - ds*(np.array(m[ns:],dtype=object)@C)
                lower = min(F(int(a),sm*ds*int(b)) for a,b in zip(v,cnt))
                if lower>0:
                    print("CERTIFIED all greedy weights with b/n >= 1/"+str(den),
                          "; exact 16*slack/n² >=",lower,
                          "; scores/cuts/round",ns,len(C),it,flush=True)
                    return
        Z = (lp.x[:nc]/cnt)[O]
        added = 0
        def addcut(v):
            nonlocal added
            if (v/cnt)@lp.x[:nc]<-1e-8:
                cuts.append(v)
                added += 1
        val,V = np.linalg.eigh(Z)
        for v in V[:,val < -1e-8].T:
            g = np.rint(256*v).astype(int)
            addcut(row(np.outer(g,g)))
        # Copositivity separation for (4H-J) o Z. For any a>=0,
        # (a*w)^T(4H-J)(a*w)>=0 by weighted Turan. Integer replay
        # makes heuristic separation safe.
        M = (4*H-J)*Z
        for a in list(np.eye(36))+[rng.random(36) for _ in range(10)]:
            x = a.copy()
            for _ in range(6):
                for i in rng.permutation(36):
                    x[i] = np.clip(x[i]-(M[i]@x)/max(M[i,i],1e-14),0,1)
            g = np.rint(128*x).astype(int)
            addcut(row(np.outer(g,g)*(4*H-J)))
        # Projected least squares for a PSD Gram trial against this Z.
        # Only the rounded integer Gram factor enters the certificate.
        P = U@U.T/2
        Y = P.copy()
        for j in range(250):
            ev,V = np.linalg.eigh(Y-(Z/Z.max())*(Y-H))
            new = (V*np.maximum(ev,0))@V.T
            Y = new+j/(j+3)*(new-P)
            P = new
        ev,V = np.linalg.eigh(P)
        G = np.rint(scale*V*np.sqrt(np.maximum(ev,0))).astype(np.int64)
        R = scale**2*H-G@G.T
        score = ds*row(12*H-3*J)-16*row(R**2)
        if (score/(ds*cnt))@lp.x[:nc] > lp.fun+1e-8:
            scores.append(score)
            added += 1
        if it%10==0 or not added:
            print("cap",den,"round",it,"relaxed score",lp.fun,
                  "new rows",added,flush=True)
        if not added:
            break
    print("cap",den,"relaxation unresolved; not a graph",flush=True)

print("greedy lift:",nc,"orbits;",len(base),"initial inequality rows",flush=True)
for den in (4,8,32):
    solve_cap(den)
```
