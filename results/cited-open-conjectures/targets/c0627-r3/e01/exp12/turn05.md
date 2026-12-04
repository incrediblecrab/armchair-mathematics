```python
from itertools import product
from collections import Counter
from math import comb, prod
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csr_matrix, eye, hstack, vstack

# Extract a replayable integer certificate, preferably one tree for every Q>=8.
U = ((np.arange(8192)[:,None] >> np.arange(13)) & 1).astype(np.int32)
arcs = ([(i,5+j) for i in range(5) for j in range(6)] +
        [(i,11) for i in range(5)] + [(5+j,12) for j in range(6)])
E = np.column_stack([U[:,a]*(1-U[:,b]) for a,b in arcs])
w = np.array([1]*30+[2]*11, dtype=np.int32)
s = E.sum(1).astype(np.int32)
X,Y = U[:,11],U[:,12]
P = np.column_stack((U[:,:5]-X[:,None], Y[:,None]-U[:,5:11], 2*(X-Y)))
eq = np.array([1]*5+[-1]*6+[1])
upper = np.array([6]*5+[4]*6+[11])
central = np.array([3,3,3,3,2,2,2,2,1,1,1,6], dtype=np.int32)

def bounds(Q, tail, hist):
    # For every dual tuple, the certified bound is affine in 1/Q before
    # flooring. Thus the finite endpoint and infinity suffice.
    keys = w.copy()
    for f,p in hist:
        keys = 2*keys+E[f]
    _,first,inv = np.unique(keys,return_index=True,return_inverse=True)
    ct = np.stack([E[:,inv==i].sum(1) for i in range(len(first))],axis=1).astype(np.int32)
    cnt = np.bincount(inv)
    ans = np.full(8192,-30000,dtype=np.int32)
    for ls in product((0,1,2,3,4,6,8),repeat=len(hist)):
        v = np.zeros(len(first),dtype=np.int32)
        a0 = b0 = 0
        for (f,p),l in zip(hist,ls):
            v += l*E[f,first]
            a0 += l*(int(s[f])-p)
            b0 += l*(1-int(s[f]))
        for mu in (0,1,2,3,4,6):
            g = v-mu*w[first]
            pos = np.maximum(0,g)
            H = cnt@pos + ct@(np.maximum(0,g+2)-pos)
            J = 2*s-H
            a,b = J-8*mu+a0,-J+30*mu+b0
            x = (Q*a+b+1)//(2*Q)
            if tail:
                x = np.minimum(x,a//2)
            ans = np.maximum(ans,x)
    return ans

def children(hist,z,bd):
    groups = {}
    cells = []
    for side in (range(5),range(5,11)):
        parts = {}
        for i in side:
            parts.setdefault(tuple(int(U[f,i]) for f,p in hist),[]).append(i)
        cells.extend(parts.values())
    p = P@z
    for n in np.flatnonzero(p>bd):
        mask = int(n)&(3<<11)
        for cell in cells:
            count = sum(int(U[n,i]) for i in cell)
            mask |= sum(1<<i for i in cell[:count])
        groups[mask] = max(groups.get(mask,-100),int(p[n]))
    return sorted(groups.items())

def propose(bd,hist,soft):
    z = central.copy()
    best,score = z.copy(),10**8
    fixed = {f for f,p in hist}
    seen = fixed.copy()
    for it in range(30):
        diff = P@z-bd
        bad = np.flatnonzero(diff>0)
        if not len(bad):
            return z
        val = int(np.maximum(0,diff).sum())
        if val<score and all(diff[f]<=0 for f in fixed):
            best,score = z.copy(),val
        fresh = [int(i) for i in bad if i not in seen]
        if not fresh and it:
            break
        seen.update(sorted(fresh,key=lambda i:-diff[i])[:72])
        ix = np.array(sorted(seen),dtype=int)
        m = len(ix)
        hard = np.array(sorted(fixed),dtype=int)
        if soft:
            zero = lambda r,c: csr_matrix((r,c))
            def stack(A,B,C):
                return hstack((csr_matrix(A),B,C),format="csr")
            mat = vstack((stack(eq[None,:],zero(1,m),zero(1,12)),
                          stack(P[ix],-eye(m),zero(m,12)),
                          stack(P[hard],zero(len(hard),m),zero(len(hard),12)),
                          stack(np.eye(12),zero(12,m),-eye(12)),
                          stack(-np.eye(12),zero(12,m),-eye(12))),format="csr")
            lo = np.r_[11,np.full(mat.shape[0]-1,-np.inf)]
            hi = np.r_[11,bd[ix],bd[hard],central,-central]
            obj = np.r_[np.zeros(12),np.ones(m),np.full(12,.001)]
            ub = np.r_[upper,np.full(m+12,np.inf)]
        else:
            mat = np.vstack((eq,P[ix]))
            lo,hi = np.r_[11,np.full(m,-np.inf)],np.r_[11,bd[ix]]
            obj,ub = np.zeros(12),upper
        res = milp(obj,integrality=np.r_[np.ones(12),np.zeros(len(obj)-12)],
                   bounds=Bounds(np.zeros(len(obj)),ub),
                   constraints=LinearConstraint(mat,lo,hi),options={"time_limit":1.5})
        if res.x is None:
            break
        z = np.rint(res.x[:12]).astype(np.int32)
        assert np.all((0<=z)&(z<=upper)) and eq@z == 11
    return best

def make_tree(Q,tail):
    tree = {}
    def go(hist):
        bd = bounds(Q,tail,hist)
        z = central if not hist else propose(bd,hist,len(hist)==1)
        kids = children(hist,z,bd)
        if (len(hist)>=2 and kids) or len(kids)>25:
            return False
        tree[tuple(f for f,p in hist)] = "".join(format(int(x),"x") for x in z)
        return all(go(hist+[(f,p)]) for f,p in kids)
    if not go([]):
        print("could not compress into one depth-two tree for",Q,tail,flush=True)
        return False

    # Replay from serialized carries without calling the optimizer.
    short = {}
    def replay(hist):
        path = tuple(f for f,p in hist)
        z = np.array([int(ch,16) for ch in tree[path]])
        assert eq@z==11 and np.all((0<=z)&(z<=upper))
        kids = children(hist,z,bounds(Q,tail,hist))
        short[path] = len(kids)
        for f,p in kids:
            replay(hist+[(f,p)])
    replay([])
    assert set(short)==set(tree)
    print("verified tree Q,tail,nodes,leaves:",Q,tail,len(tree),
          sum(not n for n in short.values()),flush=True)
    for path in sorted(tree):
        print(".".join(map(str,path)) or "root",tree[path])
    return True

if not make_tree(8,True):
    for Q,tail in ((8,False),(16,False),(32,True)):
        assert make_tree(Q,tail)

# Simple witness for a threshold-length example, independent of any flow solver.
q = 16
M = np.array([6]*26+[5]*4).reshape(5,6)
Z = np.full((5,6),4)
for i,j in ((0,0),(1,1),(2,2),(3,0),(3,1),(3,2)):
    Z[i,j] = 0
x,y = np.array([8,8,8,8,0]),np.full(6,8)
coords = np.r_[x+2*Z.sum(1),y-2*Z.sum(0)]
coords[0] += 2*Z.sum()
assert 11*15+M.sum()==341 and x.sum()+y.sum()+Z.sum()==176
assert np.all(Z<=M) and np.all(coords%q==0)
ways = prod(comb(15,int(v)) for v in [*x,*y])*prod(
    comb(int(c),int(z)) for c,z in zip(M.flat,Z.flat))
print("balanced q=16: coordinate quotients, indexed choices for this profile:",
      (coords//q).tolist(),ways,flush=True)
```
