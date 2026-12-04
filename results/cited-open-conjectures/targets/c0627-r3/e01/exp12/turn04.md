```python
from itertools import product
from collections import Counter
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csr_matrix, eye, hstack, vstack

# Try to cover ALL cap tables, branching on a second failed flow cut.
# Run Q=16 separately and handle Q>=32 by symbolic affine bounds in Q.
arcs = ([(i,5+j) for i in range(5) for j in range(6)] +
        [(i,11) for i in range(5)] + [(5+j,12) for j in range(6)])
w = np.array([1]*30+[2]*11, dtype=np.int32)
U = ((np.arange(8192)[:,None] >> np.arange(13)) & 1).astype(np.int32)
E = np.column_stack([U[:,a]*(1-U[:,b]) for a,b in arcs])
size = E.sum(1).astype(np.int32)
X,Y = U[:,11],U[:,12]
P = np.column_stack((U[:,:5]-X[:,None],Y[:,None]-U[:,5:11],2*(X-Y)))
eq = np.array([1]*5+[-1]*6+[1])
upper = np.array([6]*5+[4]*6+[11])
central = np.array([3,3,3,3,2,2,2,2,1,1,1,6])
assert eq@central == 11

def cut_bounds(Q, unbounded, history):
    # For arc capacities Q-1-d, w*d<=8Q-30. A recorded failure
    # (f,p) implies E[f]*d >= Q*(size[f]-p)+1-size[f].
    # Each dual choice proves 2*capacity(cut) >= Q*alpha+beta.
    # Capacities are integral, so floor((Q*alpha+beta+1)/(2Q))
    # is a safe integral lower bound on floor(capacity(cut)/Q).
    ans = np.full(8192,-30000,dtype=np.int32)
    cats = w.copy()
    for f,p in history:
        cats = 2*cats + E[f]
    _, first, inv = np.unique(cats,return_index=True,return_inverse=True)
    ct = np.stack([E[:,inv==i].sum(1) for i in range(len(first))],axis=1).astype(np.int32)
    counts = np.bincount(inv)
    terms = [0,1,2,3,4,6,8]
    for lam in product(terms, repeat=len(history)):
        v = np.zeros(len(first),dtype=np.int32)
        a0 = b0 = 0
        for (f,p),l in zip(history,lam):
            v += l*E[f,first]
            a0 += l*(int(size[f])-p)
            b0 += l*(1-int(size[f]))
        for mu in (0,1,2,3,4,6):
            g = v-mu*w[first]
            pos = np.maximum(0,g)
            H = int(counts@pos) + ct@(np.maximum(0,2+g)-pos)
            J = 2*size-H
            alpha,beta = J-8*mu+a0, -J+30*mu+b0
            b = (Q*alpha+beta+1)//(2*Q)
            if unbounded:
                # The expression before flooring is affine in 1/Q.
                b = np.minimum(b,alpha//2)
            ans = np.maximum(ans,b)
    return ans

def propose(bound, history, soft):
    # MILP only suggests carries; every successful certificate is checked
    # using the integer bounds on all 8192 cuts, never a solver status.
    seen = set(f for f,p in history)
    z = central.copy()
    best_z = z.copy()
    best_score = 10**8
    for _ in range(27):
        diff = P@z-bound
        bad = np.flatnonzero(diff>0)
        if not len(bad):
            return z
        score = int(np.maximum(0,diff).sum())
        if score < best_score and all(diff[f]<=0 for f,p in history):
            best_z,best_score = z.copy(),score
        fresh = [int(i) for i in bad if i not in seen]
        if not fresh and _:
            break
        seen.update(sorted(fresh,key=lambda i:-diff[i])[:72])
        ix = np.array(sorted(seen),dtype=int)
        m = len(ix)
        hard = np.array([i for i in ix if i in {f for f,p in history}],dtype=int)
        if soft:
            # Penalize violated cuts, with a small preference for central
            # carries. Future branches discharge any remaining violations.
            n = 12+m+12
            zero = lambda r,c: csr_matrix((r,c))
            def stack(A,B,C):
                return hstack((csr_matrix(A),B,C),format="csr")
            mat = vstack((
                stack(eq[None,:],zero(1,m),zero(1,12)),
                stack(P[ix],-eye(m),zero(m,12)),
                stack(P[hard],zero(len(hard),m),zero(len(hard),12)),
                stack(np.eye(12),zero(12,m),-eye(12)),
                stack(-np.eye(12),zero(12,m),-eye(12))),format="csr")
            lo = np.r_[11,np.full(mat.shape[0]-1,-np.inf)]
            hi = np.r_[11,bound[ix],bound[hard],central,-central]
            obj = np.r_[np.zeros(12),np.ones(m),np.full(12,.001)]
            ub = np.r_[upper,np.full(m+12,np.inf)]
        else:
            n = 12
            mat = np.vstack((eq,P[ix]))
            lo,hi = np.r_[11,np.full(m,-np.inf)],np.r_[11,bound[ix]]
            obj,ub = np.zeros(12),upper
        res = milp(obj, integrality=np.r_[np.ones(12),np.zeros(n-12)],
                   bounds=Bounds(np.zeros(n),ub),
                   constraints=LinearConstraint(mat,lo,hi),
                   options={"time_limit":1.5})
        if res.x is None:
            break
        z = np.rint(res.x[:12]).astype(np.int32)
        assert np.all((z>=0)&(z<=upper)) and eq@z == 11
    return best_z

def branches(history,z,bound):
    # Permute rows/columns within cells of identical memberships in prior
    # cuts. This preserves the conditioning event, even when it does not
    # preserve z: retain the largest failing p within each orbit.
    cells = []
    for part in (range(5),range(5,11)):
        d = {}
        for i in part:
            d.setdefault(tuple(int(U[f,i]) for f,p in history),[]).append(i)
        cells.extend(d.values())
    supply = P@z
    groups = {}
    for n in np.flatnonzero(supply>bound):
        mask = int(n)&(3<<11)
        for cell in cells:
            k = sum(int(U[n,i]) for i in cell)
            mask |= sum(1<<i for i in cell[:k])
        groups[mask] = max(groups.get(mask,-100),int(supply[n]))
    return sorted(groups.items())

for Q,unbounded in [(16,False),(32,True)]:
    counts = Counter()
    unresolved = []
    def visit(hist):
        depth = len(hist)
        b = cut_bounds(Q,unbounded,hist)
        z = central if not depth else propose(b,hist,soft=(depth==1))
        if np.all(P@z<=b):
            counts[depth,"certified"] += 1
            return
        if depth==2:
            unresolved.append((hist,int(np.sum(P@z>b))))
            return
        kids = branches(hist,z,b)
        counts[depth,"branches"] += len(kids)
        if depth==1 and len(kids)>25:
            unresolved.append((hist,"too many branches",len(kids)))
            return
        for k in kids:
            visit(hist+[k])
    visit([])
    print("Q, extends to infinity, exact cut-tree statistics, unresolved:",
          Q,unbounded,dict(counts),len(unresolved),flush=True)
    print("unresolved histories (mask, required supply), first 25:",
          unresolved[:25],flush=True)
```
