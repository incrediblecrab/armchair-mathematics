```python
from collections import deque
from fractions import Fraction
from functools import cache
from math import comb
from time import monotonic

import numpy as np

@cache
def tail(m, t):
    return sum(comb(m, j) for j in range((m-t)//2 + 1))

def conflicts(L, R, c, threshold):
    z = np.zeros((len(L), len(R)), dtype=np.int16)
    for h, ch in enumerate(c):
        if ch:
            z += np.maximum(L[:, h, None] + R[None, :, h] - ch, 0)
    return z < threshold

def certify(L, R, lw, rw, c, threshold, ratio):
    # Route ratio.numerator per added set into ratio.denominator per deleted set.
    need = [ratio.numerator*v for v in lw]
    free = [ratio.denominator*v for v in rw]
    flow = [{} for _ in R]
    pending = list(range(len(L)))
    for start in range(0, len(R), 64):
        if not pending:
            return None
        end = min(start+64, len(R))
        bad = conflicts(L[pending], R[start:end], c, threshold[start:end])
        live = np.ones(end-start, dtype=bool)
        nxt = []
        for h, i in enumerate(pending):
            for off in np.flatnonzero(bad[h] & live):
                j = start+int(off)
                v = min(need[i], free[j])
                flow[j][i] = v
                need[i] -= v
                free[j] -= v
                if not free[j]:
                    live[off] = False
                if not need[i]:
                    break
            if need[i]:
                nxt.append(i)
        pending = nxt

    adj = {}
    for root in pending:
        while need[root]:
            prev_l, prev_r = {root: -1}, {}
            todo = deque([root])
            target = -1
            while todo and target == -1:
                i = todo.popleft()
                if i not in adj:
                    adj[i] = np.flatnonzero(conflicts(L[i:i+1], R, c, threshold)[0])
                for j0 in adj[i]:
                    j = int(j0)
                    if j in prev_r:
                        continue
                    prev_r[j] = i
                    if free[j]:
                        target = j
                        break
                    for other in flow[j]:
                        if other not in prev_l:
                            prev_l[other] = j
                            todo.append(other)
            if target == -1:
                S, N = sorted(prev_l), sorted(prev_r)
                assert sum(rw[j] for j in N)*ratio.denominator < sum(lw[i] for i in S)*ratio.numerator
                return S, N
            path = []
            j = target
            v = min(free[j], need[root])
            while True:
                i = prev_r[j]
                old = prev_l[i]
                path.append((i,j,old))
                if old == -1:
                    break
                v = min(v, flow[old][i])
                j = old
            for i,j,old in path:
                flow[j][i] = flow[j].get(i,0)+v
                if old != -1:
                    flow[old][i] -= v
                    if not flow[old][i]:
                        del flow[old][i]
            free[target] -= v
            need[root] -= v
    return None

def run_case(p, q, d, deadline):
    n = p+q+d
    vals = [(2*tail(x,p)*tail(n-1-x,q),x) for x in range(p,n-q,2)]
    best = max(v for v,x in vals)
    ratio = Fraction(2 if p == q == 2 else 3, 1 if p == q == 2 else 2)
    cuts = nonempty = left_total = 0
    witness = None
    for v,x in vals:
        if v != best:
            continue
        y = n-1-x
        layers = {}
        for k in range(p,n-q+1):
            t = max(p,2*k-n+q)
            for i in range(min(k-t,(n-t)//2)+1):
                layers.setdefault(t+2*i,[]).append((k,t,i))
        def cells(s):
            a,b = min(s,x),max(0,s-x-1)
            return (a,x-a,1,b,y-b)
        for s in sorted(layers,key=lambda s: np.prod(np.array(cells(s))+1)):
            c = cells(s)
            u = np.indices(tuple(h+1 for h in c),dtype=np.int16).reshape(5,-1).T
            ranks = u.sum(1,dtype=np.int16)
            pref = u[:,0]+(s>x)*u[:,2]+u[:,3]
            P = (u[:,0]+u[:,1] >= (x+p)//2) & (u[:,3]+u[:,4] <= (y-q)//2)
            wt = [[comb(h,a) for a in range(h+1)] for h in c]
            def weights(V):
                ans = np.ones(len(V),dtype=object)
                for j in range(5):
                    ans *= np.array(wt[j],dtype=object)[V[:,j]]
                return ans.tolist()
            R = u[P]
            rw = weights(R)
            order = sorted(range(len(R)),key=rw.__getitem__,reverse=True)
            R, rw = R[order], [rw[j] for j in order]
            rr = R.sum(1,dtype=np.int16)
            assert sum(rw) == best
            # P intersect H can remain on the right: it has no conflict edges.
            for k,t,i in layers[s]:
                if monotonic() >= deadline:
                    print("PARTIAL (n,p,q,d)",(n,p,q,d),"completed cuts/nonempty",cuts,nonempty,
                          "certified lower bound",ratio,"first untested (x,k,t,i)",(x,k,t,i),flush=True)
                    return False
                L = u[(~P) & (ranks==k) & (pref>=t+i)]
                cuts += 1
                if not len(L):
                    continue
                nonempty += 1
                lw = weights(L)
                left_total += sum(lw)
                order = sorted(range(len(L)),key=lw.__getitem__,reverse=True)
                L, lw = L[order], [lw[j] for j in order]
                threshold = np.maximum(p,q+k+rr-n)
                while True:
                    fail = certify(L,R,lw,rw,c,threshold,ratio)
                    if fail is None:
                        break
                    S,N = fail
                    added, removed = sum(lw[j] for j in S),sum(rw[j] for j in N)
                    ratio = Fraction(removed,added)
                    witness = ((x,y,k,t,i),added,removed)
                    if removed < added:
                        keep = np.ones(len(R),dtype=bool)
                        keep[N] = False
                        V = np.vstack((R[keep],L[S]))
                        cc = np.asarray(c)
                        mi = min(int(np.maximum(h+V-cc,0).sum(1).min()) for h in V)
                        mo = min(int(np.maximum(cc-h-V,0).sum(1).min()) for h in V)
                        assert mi >= p and mo >= q
                        print("COUNTEREXAMPLE (n,p,q)",(n,p,q),"benchmark",best,
                              "new size",best+added-removed,"minima",mi,mo,
                              "witness",witness,"cells",c,"add",L[S].tolist(),
                              "remove",R[N].tolist(),flush=True)
                        return False
    print("COMPLETE (n,p,q,d)",(n,p,q,d),"benchmark",best,
          "cuts/nonempty/sum_unit_mincuts",(cuts,nonempty,left_total),
          "min expansion",("=" if witness else ">="),ratio,"witness",witness,flush=True)
    return True

deadline = monotonic()+248
for d in (33,45,61,75):
    for p,q in ((2,2),(2,7),(5,5),(4,11),(8,8)):
        if not run_case(p,q,d,deadline):
            break
    else:
        continue
    break
```
