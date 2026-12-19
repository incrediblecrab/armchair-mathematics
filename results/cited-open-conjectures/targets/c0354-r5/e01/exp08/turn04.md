```python
from collections import deque
from fractions import Fraction
from functools import cache, lru_cache
from math import comb, prod
from time import monotonic
import numpy as np

@cache
def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

@cache
def T(n, h):
    return sum(C(n, j) for j in range(h+1))

@lru_cache(8192)
def parts(c, h):
    if not c:
        return ((),) if h == 0 else ()
    return tuple((v,)+w for v in range(max(0,h-sum(c[1:])),min(h,c[0])+1)
                 for w in parts(c[1:],h-v))

def block_score(p,q,r,a):
    return 2*T(p+2*a,a)*T(q+2*(r-a),r-a)

def crossover(p,r,a):
    def wins(q):
        return block_score(p,q,r,a) >= block_score(p,q,r,a+1)
    lo, hi = 1, 2
    while not wins(hi):
        hi *= 2
    while hi-lo > 1:
        m = (lo+hi)//2
        if wins(m):
            hi = m
        else:
            lo = m
    return hi

def boundary(p,q,a,b):
    # k=p+a+b, prefix length x+2. All additions form one profile.
    x,y = p+2*a,q+2*b
    A = C(x,a+1)*C(y-1,b-1)
    D = C(x,a)*T(y-1,b)
    return Fraction(D,A), A, D

def transport(L,R,lw,rw,c,tau,ratio):
    m = len(L)
    demand = [ratio.numerator*v for v in lw]
    free = [ratio.denominator*v for v in rw]
    flow = [{} for j in rw]
    def edges(U,V,threshold):
        v = np.zeros((len(U),len(V)),dtype=np.int32)
        for h,ch in enumerate(c):
            if ch:
                v += np.maximum(U[:,h,None]+V[None,:,h]-ch,0)
        return v < threshold
    active = list(range(m))
    for j0 in range(0,len(R),48):
        if not active:
            return None
        j1 = min(j0+48,len(R))
        adj = edges(L[active],R[j0:j1],tau[j0:j1])
        live = np.ones(j1-j0,dtype=bool)
        remain = []
        for u,i in enumerate(active):
            for off in np.flatnonzero(adj[u]&live):
                j = j0+int(off)
                v = min(demand[i],free[j])
                flow[j][i] = v
                demand[i] -= v
                free[j] -= v
                if free[j] == 0:
                    live[off] = False
                if demand[i] == 0:
                    break
            if demand[i]:
                remain.append(i)
        active = remain
    nbr = {}
    for root in active:
        while demand[root]:
            Q = deque([root])
            prevL,prevR = {root:-1},{}
            target = -1
            while Q and target == -1:
                i = Q.popleft()
                if i not in nbr:
                    nbr[i] = np.flatnonzero(edges(L[i:i+1],R,tau)[0]).tolist()
                for j in nbr[i]:
                    if j in prevR:
                        continue
                    prevR[j] = i
                    if free[j]:
                        target = j
                        break
                    for u in flow[j]:
                        if u not in prevL:
                            prevL[u] = j
                            Q.append(u)
            if target == -1:
                S,N = list(prevL),list(prevR)
                assert sum(rw[j] for j in N)*ratio.denominator < sum(lw[i] for i in S)*ratio.numerator
                return S,N
            path = []
            j = target
            v = min(demand[root],free[j])
            while True:
                i = prevR[j]
                old = prevL[i]
                path.append((i,j,old))
                if old == -1:
                    break
                v = min(v,flow[old][i])
                j = old
            for i,j,old in path:
                flow[j][i] = flow[j].get(i,0)+v
                if old != -1:
                    flow[old][i] -= v
                    if flow[old][i] == 0:
                        del flow[old][i]
            demand[root] -= v
            free[target] -= v
    return None

def examine(p,q,r,deadline):
    n = p+q+2*r+1
    scores = [block_score(p,q,r,a) for a in range(r+1)]
    best = max(scores)
    opts = [a for a,v in enumerate(scores) if v==best]
    seed = []
    for a in opts:
        b = r-a
        if b:
            seed.append((*boundary(p,q,a,b),a,p+r,p,a+1))
        if a:
            # Complement and reverse: the exchanged prefix becomes length x-1.
            seed.append((*boundary(q,p,b,a),a,p+r+1,p+1,a-1))
    ratio,added,removed,aa,kk,tt,ii = min(seed)
    witness = (aa,kk,tt,ii,added,removed)
    initial = ratio
    assert ratio >= 1
    cuts = nonempty = 0
    for a in opts:
        b = r-a
        x,y = p+2*a,q+2*b
        by_s = {}
        for k in range(p,n-q+1):
            t = max(p,2*k-n+q)
            for i in range(min(k-t,(n-t)//2)+1):
                by_s.setdefault(t+2*i,[]).append((k,t,i))
        for s in sorted(by_s,key=lambda s:abs(s-x)):
            d,e = min(s,x),max(0,s-x-1)
            c = (d,x-d,1,e,y-e)
            split = 1 if s<=x else 4
            def wt(row):
                return prod(C(ch,min(h,ch-h)) for ch,h in zip(c,row))
            R0 = [(c[0]-h,c[1]-j,z,f,g) for v in range(a+1)
                  for h,j in parts(c[:2],v) for z in range(2)
                  for u in range(b+1) for f,g in parts(c[3:],u)]
            R0 = sorted(((wt(V),V) for V in R0),reverse=True)
            rw = [w for w,V in R0]
            R = np.asarray([V for w,V in R0],dtype=np.int32)
            rr,rp = R.sum(1),R[:,:split].sum(1)
            assert sum(rw)==best
            for k,t,i in by_s[s]:
                if monotonic() >= deadline:
                    print("PARTIAL",(n,p,q),"cuts/nonempty",cuts,nonempty,
                          "lower bound on completed cuts",str(ratio),flush=True)
                    return False
                Hminus = []
                for h in range(i+1):
                    for left in parts(c[:split],h):
                        left = tuple(ch-j for ch,j in zip(c,left))
                        for right in parts(c[split:],k-s+h):
                            V = left+right
                            if V[0]+V[1]<x-a or V[3]+V[4]>b:
                                Hminus.append((wt(V),V))
                Hminus.sort(reverse=True)
                cuts += 1
                massH = sum(C(s,h)*C(n-s,k-s+h) for h in range(i+1))
                overlap = sum(rw[j] for j in np.flatnonzero((rr==k)&(rp>=t+i)))
                assert sum(w for w,V in Hminus)==massH-overlap
                if not Hminus:
                    continue
                nonempty += 1
                lw = [w for w,V in Hminus]
                L = np.asarray([V for w,V in Hminus],dtype=np.int32)
                tau = np.maximum(p,q+k+rr-n)
                while True:
                    fail = transport(L,R,lw,rw,c,tau,ratio)
                    if fail is None:
                        break
                    S,N = fail
                    added,removed = sum(lw[j] for j in S),sum(rw[j] for j in N)
                    ratio = Fraction(removed,added)
                    witness = (a,k,t,i,added,removed)
                    if ratio<1:
                        keep = np.ones(len(R),dtype=bool)
                        keep[N] = False
                        V = np.vstack((R[keep],L[S]))
                        cc = np.asarray(c)
                        mi = min(int(np.maximum(u+V-cc,0).sum(1).min()) for u in V)
                        mo = min(int(np.maximum(cc-u-V,0).sum(1).min()) for u in V)
                        assert mi>=p and mo>=q
                        print("COUNTEREXAMPLE",(n,p,q),"best,size",best,best+added-removed,
                              "x,y,c",x,y,c,"a,k,t,i,added,removed",witness,
                              "minimum intersection,omissions",mi,mo,
                              "add",L[S].tolist(),"remove",R[N].tolist(),flush=True)
                        return False
    print("COMPLETE (n,p,q,excess)",(n,p,q,2*r+1),"optimal a",opts,
          "cuts/nonempty",(cuts,nonempty),"min expansion",str(ratio),
          "boundary exact?",ratio==initial,
          "witness (a,k,t,i,added,removed)",witness,flush=True)
    return True

deadline = monotonic()+247
for p,r,a in [(4096,3,1),(257,7,2),(127,11,3),(40,16,5),
              (24,25,7),(30,29,9),(68,40,13),(50,50,14)]:
    q0 = crossover(p,r,a)
    for q in (q0-1,q0):
        if q>=2 and not examine(p,q,r,deadline):
            break
    else:
        continue
    break
```
