```python
from math import comb
from collections import Counter
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

# Necessary conditions on every coordinate split of a quartic, retaining
# all five integer coefficients of the layer polynomial, not just its slope.
# Y(t) = sum_k (#negative vertices on layer k) t^k = (1+t)^(n-4) Q(t).
# Every positive-singleton quartic witness can be studied in this orientation
# after pinning zero singletons. Child restrictions need NOT have positive singles.
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def raw(n):
    M = np.array([[C(n-4,k-j) for j in range(5)] for k in range(n+1)])
    cap = np.array([C(n,k) for k in range(n+1)])
    out = []
    for e in range(2):
        for h in range(2):
            for u in range(-(n-4)*e,n+1-(n-4)*e):
                for w in range(-(n-4)*h,n+1-(n-4)*h):
                    q = np.tile([e,u,0,w,h],(17,1))
                    q[:,2] = np.arange(17)-e-u-w-h
                    Y = q @ M.T
                    out.extend(q[((Y>=0)&(Y<=cap)).all(axis=1)])
    return np.array(out,dtype=np.int64)

def pack(q):
    # Collision-free on all vectors encountered here, including differences.
    assert (np.abs(q)<63).all()
    return q @ np.array([128**j for j in range(5)],dtype=np.int64)

def incidence(R,target):
    # A parent has n (possibly repeated) members of R summing to target.
    # Return False only with an exactly verified rational separating vector.
    if not len(R):
        return False
    n = target[0]
    D = R*n - target[1:]
    res = linprog([0]*5,A_ub=-D,b_ub=-np.ones(len(R)),bounds=(None,None),method="highs")
    if res.success:
        z = np.array([round(float(x)*(1<<30)) for x in res.x],dtype=object)
        if min(D.astype(object) @ z)>0:
            return False
    return True

for n in range(9,21):
    child = raw(n-1)
    keys = np.sort(pack(child))
    bins = {e:child[child[:,0]==e] for e in range(2)}
    root = raw(n)
    moment = np.array([-4,-2,0,2,4])
    stats = Counter()
    best = []
    for q in root[root@moment>=16]:
        L8 = int(q@moment)
        p = bins[q[0]]
        # Y_parent=Y_{i,0}+t*Y_{i,1}; solve for the complementary child.
        v = np.empty_like(p)
        v[:,:4] = q[:4]+q[1:]-p[:,1:]
        v[:,4] = q[4]
        vk = pack(v)
        ii = np.minimum(np.searchsorted(keys,vk),len(keys)-1)
        # 8*a_i = sum Q_parent - sum Q_{i,0}.
        m = q.sum()-p.sum(axis=1)
        keep = (keys[ii]==vk)&(m>=1)&(m<=8)
        R = p[keep]
        stats["raw L8",L8] += 1
        # sum_i Y_{i,0} = nY-tY', coefficient by coefficient.
        target = np.r_[n,(n-np.arange(5))*q + np.r_[0,np.arange(4,0,-1)*q[:4]]]
        if incidence(R,target):
            stats["split-feasible L8",L8] += 1
            if len(best)<3 or L8>best[0][0]:
                best.append((L8,tuple(map(int,q)),sorted(set(map(int,m[keep])))))
                best = sorted(best,reverse=True)[:3]
    print(n,"raw child profiles",len(child),"raw / one-coordinate survivors by 8L",
          sorted(stats.items()),"examples (8L,Q,possible singleton numerators)",
          best,flush=True)
```
