```python
from itertools import product
from collections import Counter
import time, numpy as np

def mixed(q, seconds):
    orders = [q]*5 + [3,3]
    weights = [1,2,4,5,7,1,-1]
    caps = np.array([m-1 for m in orders+[q]]*2, dtype=np.int32)
    L, target = 10*q-1, 5*q
    rows = []
    for t in range(1-q,q):
        choices = []
        for m,w in zip(orders,weights):
            a = (-w*t) % m
            choices.append([a] if a == 0 else [a,a-m])
        for b in product(*choices):
            d = b+(t,)
            l = sum(map(abs,d))
            if l <= target and (target-l)%2 == 0:
                rows.append((l,d))
    rows.sort()
    lengths = np.array([l for l,d in rows], dtype=np.int32)
    ds = np.array([d for l,d in rows], dtype=np.int32)
    need = np.concatenate((np.maximum(ds,0),np.maximum(-ds,0)), axis=1)
    h = len(caps)//2
    def top(U, indices):
        slack = U-need[indices]
        return lengths[indices] + 2*np.minimum(slack[:,:h],slack[:,h:]).sum(axis=1)
    def acceptable(U):
        ix = np.flatnonzero(np.all(need <= U,axis=1))
        return ix[top(U,ix) >= target]
    base = caps.copy()
    base[h-1], base[-1] = 1, 0
    ix = acceptable(base)
    print("q",q,"saturated basis plus one diagonal:",
          "length",sum(base),"imbalance vectors covering target",len(ix),
          "first (min, d, max)",(rows[ix[0]],int(top(base,[ix[0]])[0])) if len(ix) else None,
          flush=True)

    # Cover all boxes lo <= profile <= U having total L, by branching
    # only on counts a profile avoiding a chosen witness would have to lose.
    stats = Counter()
    start = time.monotonic()
    def visit(lo,U):
        stats["boxes"] += 1
        if stats["boxes"]%512 == 0 and time.monotonic()-start > seconds:
            raise TimeoutError
        r = int(U.sum())-L
        assert r >= 0 and lo.sum() <= L
        lo = np.maximum(lo,U-r)
        ix = acceptable(U)
        if not len(ix):
            P = U.copy()
            for j in range(len(P)):
                n = min(r,int(P[j]-lo[j]))
                P[j] -= n
                r -= n
            assert r == 0 and P.sum() == L and not len(acceptable(P))
            return P.tolist()
        # If d is retained, each deleted term lowers its maximum length
        # by at most two. Thus these d need no prescribed padding at all.
        robust = ix[top(U,ix)-2*r >= target]
        if len(robust):
            req = need[robust]
            costs = U-req+1
            active = req>lo
            if np.any(~np.any(active,axis=1)):
                stats["closed_by_imbalance"] += 1
                return
            score = np.where(active,np.exp2(-costs/(q/7)),0).sum(axis=1)
            w = req[np.argmin(score)].copy()
        else:
            i = ix[0]
            w = need[i].copy()
            k = (target-int(lengths[i]))//2
            # Explicitly pad d to a target-length witness in U.
            while k:
                j = int(np.argmax(np.minimum(U[:h]-w[:h],U[h:]-w[h:])))
                assert min(U[j]-w[j],U[h+j]-w[h+j]) > 0
                w[j] += 1
                w[h+j] += 1
                k -= 1
            stats["padded"] += 1
        # Partition failures by the first component below its requirement.
        lo = lo.copy()
        for j in sorted(np.flatnonzero(w>lo),key=lambda j: int(U[j]-w[j])):
            V = U.copy()
            V[j] = w[j]-1
            ans = visit(lo,V)
            if ans is not None:
                return ans
            lo[j] = w[j]
            if lo.sum()>L:
                break
        return None
    try:
        ans = visit(caps*0,caps)
        print("q",q,"EXHAUSTIVE:","no avoiding profile" if ans is None else ("COUNTEREXAMPLE A then B",ans),
              dict(stats),flush=True)
    except TimeoutError:
        print("q",q,"incomplete",dict(stats),flush=True)

mixed(9,65)
mixed(27,65)
```
