```python
from itertools import product, combinations
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np

def oracle(q, support):
    m, L = q - 1, 5*q
    n = 5 if support == 1 else 7
    V = np.eye(n, dtype=int) if support == 1 else np.vstack((
        np.eye(4, dtype=int), np.ones(4, dtype=int),
        np.zeros(4, dtype=int), [1,1,0,0]))
    if support == 1:
        points = np.vstack((V, 1-V, [1,1,0,0,0], [0,0,1,1,0]))
    else:
        points = np.vstack((np.column_stack((V,np.zeros(n,int))),
                            np.column_stack((1-V,np.ones(n,int)))))
    def lifts(x):
        r = x % q
        return (r,r-q) if r else (0,)
    def profiles():
        if support == 1:
            for Y in range(5*m+1):
                for z in range(q):
                    t = (-3*Y-z) % q
                    for d in product(*(lifts(-Y-b) for b in (z,z,t,t,0))):
                        if sum(d) == L-2*Y-z-t:
                            yield d,Y,(z,t)
        else:
            for Y in range(0,L+1,q):
                for a,b in product(range(-m,m+1),repeat=2):
                    for f in product(lifts(-a-b),lifts(-a-b),lifts(-a),lifts(-a)):
                        c = L-2*Y-sum(f)-a-b
                        if -m <= c <= m:
                            yield f+(a,c,b),Y,()
    rows = []
    for d,Y,e in profiles():
        p = tuple(max(x,0) for x in d)
        b = tuple(max(-x,0) for x in d)
        r = Y-sum(b)
        if 0 <= r <= sum(m-abs(x) for x in d):
            rows.append((p,b,r,e))
    # Try profiles with small mandatory counts first.
    rows.sort(key=lambda row: max(row[0]+row[1]+row[3]))
    P,B,R,E = (np.array(x,dtype=np.int32) for x in zip(*rows))
    @lru_cache(maxsize=16384)
    def witness(cap):
        if sum(cap) < L:
            return None
        A = np.array(cap[:n],dtype=np.int32)
        U = np.array(cap[n:2*n],dtype=np.int32)
        ext = np.array(cap[2*n:],dtype=np.int32)
        start = 0
        for end in (16,96,512,len(R)):
            end = min(end,len(R))
            if end <= start:
                continue
            s = slice(start,end)
            room = np.minimum(A-P[s],U-B[s])
            ok = ((room.min(axis=1)>=0) & (room.sum(axis=1)>=R[s])
                  & (E[s]<=ext).all(axis=1))
            idx = np.flatnonzero(ok)
            if idx.size:
                i = start+int(idx[0])
                room = room[idx[0]].tolist()
                g = [0]*n
                for _ in range(int(R[i])):
                    j = max((j for j in range(n) if room[j]>g[j]),
                            key=lambda j: room[j]-g[j])
                    g[j] += 1
                w = tuple(map(int,np.r_[P[i]+g,B[i]+g,E[i]]))
                assert sum(w)==L and all(x<=y for x,y in zip(w,cap))
                assert np.all((np.array(w)@points)%q==0)
                return w
            start = end
        return None
    return witness,len(rows)

def compositions(total,n):
    if n==1:
        yield (total,)
    else:
        for i in range(total+1):
            for r in compositions(total-i,n-1):
                yield (i,)+r

def cover(q,D,witness,seconds):
    m,T=q-1,10*q-5
    start=monotonic()
    nodes=cuts=0
    candidate=None
    def visit(lo,hi):
        nonlocal nodes,cuts,candidate
        nodes+=1
        if nodes%64==0 and monotonic()-start>seconds:
            raise TimeoutError
        slack=sum(hi)-T
        if slack<0:
            return
        lo=tuple(max(a,b-slack) for a,b in zip(lo,hi))
        # Prefer a witness far below the still-branchable upper bounds.
        for shift in range(m,-1,-1):
            cap=tuple(max(a,b-shift) for a,b in zip(lo,hi))
            if sum(cap)<5*q:
                continue
            w=witness(cap)
            if w is not None:
                break
        else:
            candidate=list(hi)
            for i in range(D):
                take=min(candidate[i]-lo[i],slack)
                candidate[i]-=take
                slack-=take
            assert sum(candidate)==T and witness(tuple(candidate)) is None
            raise StopIteration
        cuts+=1
        lo=list(lo)
        ix=sorted((i for i in range(D) if lo[i]<w[i]),
                  key=lambda i: hi[i]-w[i],reverse=True)
        for i in ix:
            if hi[i]-w[i]+1<=slack:
                h=list(hi)
                h[i]=w[i]-1
                visit(tuple(lo),tuple(h))
            lo[i]=w[i]
    try:
        visit((0,)*D,(m,)*D)
        status="EXHAUSTED"
    except TimeoutError:
        status="time limit (partial)"
    except StopIteration:
        status="CANDIDATE"
    return status,nodes,cuts,candidate,round(monotonic()-start,2)

q=8
for support,D in ((1,12),(2,14)):
    w,profiles=oracle(q,support)
    m=q-1
    bases=[tuple(range(5))] if support==1 else list(combinations(range(7),5))
    tested=missing=0
    example=None
    for base in bases:
        n=5 if support==1 else 7
        fixed=set(base)|{n+i for i in base}
        free=sorted(set(range(D))-fixed)
        for extra in compositions(5,len(free)):
            cap=[m if i in fixed else 0 for i in range(D)]
            for i,x in zip(free,extra):
                cap[i]=x
            cert=w(tuple(cap))
            tested+=1
            if cert is None:
                missing+=1
                if example is None:
                    example=cap
    num=sum((-1)**j*comb(D,j)*comb(D*m-(10*q-5)-q*j+D-1,D-1)
            for j in range((D*m-(10*q-5))//q+1))
    print("q",q,"support",support,"profiles",profiles,"saturated-base tests",tested,
          "no witness",missing,"first",example,"full capacity space",num,flush=True)
    print("cover",cover(q,D,w,85),"oracle cache",w.cache_info(),flush=True)
```
