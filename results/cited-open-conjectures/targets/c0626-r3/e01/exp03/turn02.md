```python
from itertools import product
from collections import Counter
import time
import numpy as np

def two(q, seconds):
    h = 7
    L, K = 10*q-5, 5*q
    cap = np.full(2*h, q-1, dtype=np.int16)
    weights = (1,-1,2,-2,3)
    ds = []
    for t,u in product(range(1-q,q), repeat=2):
        residues = [(-t-a*u) % q for a in weights]
        for b in product(*[(r,r-q) if r else (0,) for r in residues]):
            d = b+(t,u)
            l = sum(map(abs,d))
            if l <= K and (K-l)%2 == 0:
                ds.append(d)
    ds = np.array(ds,dtype=np.int16)
    ls = np.abs(ds).sum(axis=1,dtype=np.int32)
    order = np.argsort(ls,kind='stable')
    ds,ls = ds[order],ls[order]
    need = np.concatenate((np.maximum(ds,0),np.maximum(-ds,0)),axis=1)
    cuts = sorted(set(min(len(ds),n) for n in (256,2048,len(ds))))
    print("two diagonals q",q,"K",K,"L",L,"interval rows",len(ds),
          "shortest odd relation",ls[0],flush=True)

    def verify(P):
        count = np.all(need <= P,axis=1)
        tops = int(P.sum())-np.abs(ds-(P[:h]-P[h:])).sum(axis=1)
        return int(np.count_nonzero(count & (tops>=K)))

    stats = Counter()
    start = time.monotonic()
    def visit(lo,U):
        stats["boxes"] += 1
        if stats["boxes"] % 128 == 0 and time.monotonic()-start >= seconds:
            raise TimeoutError
        U = np.minimum(U,lo+L-int(lo.sum()))
        r = int(U.sum())-L
        lo = np.maximum(lo,U-r)
        assert r >= 0 and lo.sum() <= L and np.all(lo<=U)
        delta = U[:h]-U[h:]
        first = None
        begin = 0
        for end in cuts:
            d = ds[begin:end]
            req = need[begin:end]
            ok = np.all(req<=U,axis=1)
            dist = np.abs(d-delta).sum(axis=1,dtype=np.int32)
            ix = np.flatnonzero(ok & (dist <= L-r-K))
            if len(ix):
                ww = req[ix]
                active = ww>lo
                if np.any(~np.any(active,axis=1)):
                    stats["closed_robust"] += 1
                    return
                costs = U-ww+1
                scores = np.where(active,np.exp2(-costs/(q/7)),0).sum(axis=1)
                w = ww[np.argmin(scores)].copy()
                break
            if first is None:
                ix = np.flatnonzero(ok & (dist <= L+r-K))
                if len(ix):
                    first = begin+int(ix[0])
            begin = end
        else:
            if first is None:
                P = U.copy()
                for j in range(len(P)):
                    x = min(r,int(P[j]-lo[j]))
                    P[j] -= x
                    r -= x
                assert r == 0 and P.sum() == L and verify(P)==0
                return P.tolist()
            # Pick a concrete witness, maximizing deletion cost for each
            # coordinate not already guaranteed by the box lower bounds.
            stats["padded"] += 1
            floor = need[first]
            k = (K-int(ls[first]))//2
            def room(c):
                slack = np.maximum(lo,U-c)-floor
                return np.minimum(slack[:h],slack[h:])
            low,high = 0,q
            while high-low>1:
                c = (low+high)//2
                a = room(c)
                if a.min()>=0 and a.sum()>=k:
                    low=c
                else:
                    high=c
            a = room(low)
            w = floor.copy()
            for j in np.argsort(-a):
                x = min(k,int(a[j]))
                w[j] += x
                w[j+h] += x
                k -= x
            assert k==0
        lo = lo.copy()
        for j in sorted(np.flatnonzero(w>lo),key=lambda j:int(U[j]-w[j])):
            V = U.copy()
            V[j] = w[j]-1
            ans = visit(lo,V)
            if ans is not None:
                return ans
            lo[j] = w[j]
            if lo.sum()>L:
                break
        return None

    for j in (5,6):
        P=cap.copy()
        P[5:7]=P[h+5:h+7]=0
        P[j]=5
        assert P.sum()==L
        print("saturated basis plus five copies of diagonal",j-4,
              "covering rows",verify(P),flush=True)
    try:
        ans = visit(cap*0,cap)
        print("EXHAUSTIVE q",q,"no avoiding profile" if ans is None else
              ("COUNTEREXAMPLE, all A then all B",ans),dict(stats),flush=True)
    except TimeoutError:
        print("INCOMPLETE q",q,dict(stats),flush=True)

two(9,115)
two(27,115)
```
