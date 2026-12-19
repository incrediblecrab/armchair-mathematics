```python
from math import comb
from time import monotonic
from functools import lru_cache
import numpy as np

start = monotonic()
H = 13
ab = [(a,d-a) for d in range(6) for a in range(d+1)]

def S(t,k):
    return sum(comb(t,j) for j in range(k+1))

def bits(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

def graph():
    words = np.arange(8192,dtype=np.int16)
    pre = np.zeros((14,8192),dtype=np.int8)
    for h in range(1,14):
        pre[h] = pre[h-1]+((words>>(h-1))&1)
    peak = np.maximum.reduce([2*pre[h]-h for h in range(14)])
    ul,gl = [],[]
    for g,(a,b) in enumerate(ab):
        u = words[peak >= np.maximum(2*a,2*pre[-1]+2*b-13)]
        ul.extend(u)
        gl.extend([g]*len(u))
    u,g = np.asarray(ul,dtype=np.int16),np.asarray(gl)
    a,b = np.array(ab,dtype=np.int8)[g].T
    k = pre[-1,u]
    D = np.zeros((8192,8192),dtype=np.int8)
    for h in range(1,14):
        for i in range(0,8192,128):
            sl = slice(i,i+128)
            np.maximum(D[sl],pre[h,sl,None]+pre[h,None,:]-h,out=D[sl])
    seen,rep,ids = {},[],[]
    for j,U in enumerate(u):
        bad = D[U,u] < np.maximum(a[j]+a,k[j]+k+b[j]+b-13)
        assert not bad[j]
        key = np.packbits(bad,bitorder="little").tobytes()
        cl = seen.get(key)
        if cl is None:
            cl = len(rep)
            rep.append(j)
            seen[key] = cl
        ids.append(cl)
    del D
    ids,rep = np.array(ids),np.array(rep)
    arr = np.empty((len(rep),(len(rep)+7)//8),dtype=np.uint8)
    for key,cl in seen.items():
        arr[cl] = np.packbits(np.unpackbits(np.frombuffer(key,dtype=np.uint8),
                              bitorder="little")[rep],bitorder="little")
    assert (len(u),len(rep))==(28382,19041)
    return a,u,b,g,pre,ids,arr

a,u,b,g,pre,ids,arr = graph()
m,n = len(u),len(arr)
pc = np.array([j.bit_count() for j in range(256)],dtype=np.uint8)
degree = pc[arr].sum(axis=1)
assert int(degree.sum())==63531860
pidx = {(int(A),int(U),int(B)):j for j,(A,U,B) in enumerate(zip(a,u,b))}
height = pre[:,u]-a
nb = (m+7)//8

def cover(rows,w):
    active = bits(w>0)
    rem = w.tolist()
    cost = 0
    while active:
        candidates = active
        clique = []
        while candidates:
            j = (candidates & -candidates).bit_length()-1
            clique.append(j)
            candidates &= rows[j]
        charge = min(rem[j] for j in clique)
        cost += charge
        for j in clique:
            rem[j] -= charge
            if rem[j]==0:
                active ^= 1<<j
    return cost

def solve(p,q,limit):
    split = [2*S(p+2*i,i)*S(q+12-2*i,6-i) for i in range(7)]
    P,i = max(split),split.index(max(split))
    rw = np.array([comb(p,A)*comb(q,B) for A,B in ab],dtype=np.int64)[g]
    initial = bits(rw>0)
    R = p-a+pre[-1,u]+b
    base = np.zeros(n,dtype=np.int64)
    np.add.at(base,ids,rw)
    orders = []
    for x,y,alpha,seed in [(p,q,.5,0),(2,3,.35,1),(3,6,.5,0),(3,3,.5,2)]:
        ww = np.zeros(n,dtype=np.int64)
        np.add.at(ww,ids,np.array([comb(x,A)*comb(y,B) for A,B in ab])[g])
        perm = np.lexsort((np.random.default_rng(seed).random(n),
                           degree/np.maximum(ww,1)**alpha))
        rows = [bits(np.unpackbits(arr[t],bitorder="little")[perm]) for t in perm]
        orders.append((rows,perm))
    def maskarray(mask):
        return np.unpackbits(np.frombuffer(mask.to_bytes(nb,"little"),dtype=np.uint8),
                             bitorder="little")[:m].astype(bool)
    @lru_cache(maxsize=2048)
    def bound(mask):
        alive = maskarray(mask)
        w = np.zeros(n,dtype=np.int64)
        np.add.at(w,ids[alive],rw[alive])
        B = int(w.sum())
        for rows,perm in orders:
            if B<=P:
                break
            B = min(B,cover(rows,w[perm]))
        return B

    def marker(t,h,l):
        # Leftmost t-set with at most l points in [h].
        M = ((1<<l)-1) | (((1<<(t-l))-1)<<h)
        key = (p-(M&((1<<p)-1)).bit_count(),(M>>p)&8191,(M>>(p+13)).bit_count())
        return pidx.get(key)
    events = {}
    def event(j):
        if j not in events:
            incl = bits(np.unpackbits(arr[ids[j]],bitorder="little")[ids])
            # If j is absent, any profile whose leftmost realization
            # shifts to j's leftmost realization must also be absent.
            exc = bits((R==R[j]) & np.all(height<=height[:,j,None],axis=0))
            assert not (incl>>j)&1 and (exc>>j)&1
            events[j] = incl,exc
        return events[j]
    ranks = sorted(set(map(int,R[rw>0])))
    for t in ranks:
        for h in range(p,p+14):
            for l in range(max(0,t-(p+q+13-h)),min(h,t)+1):
                j = marker(t,h,l)
                if j is not None and rw[j]:
                    event(j)
    # First partition violations of the optimal split, as in turn 5.
    outer = []
    for side,h,fail in [('L',p+2*i,p+i-1),('R',p+2*i+1,None)]:
        for t in ranks:
            l = min(t,fail if fail is not None else t-(7-i))
            if l<0 or l>h or t-l>p+q+13-h:
                continue
            group = bits((rw>0)&(R==t)&(p+height[h-p]<=l))
            if group:
                j = marker(t,h,l)
                assert j is not None and group & ~event(j)[1]==0
                outer.append((int(degree[ids[j]]),side,t,j,group))
    outer.sort(key=lambda z:z[0])
    rem = initial
    hot = []
    bmax = 0
    for _,side,t,j,group in outer:
        if rem & (1<<j):
            yes = rem & ~events[j][0]
            B = bound(yes)
            bmax = max(bmax,B)
            if B>P:
                hot.append((B,side,t,yes))
        rem &= ~group
    inside = int(rw[maskarray(rem)].sum())
    assert inside<=P
    print((p,q),"P",P,"inside",inside,"open first branches",
          [(s,t,B-P) for B,s,t,_ in hot],"events available",len(events),flush=True)

    nodes = 0
    depth_max = 0
    def refine(mask,B,depth):
        nonlocal nodes,depth_max
        if B<=P or monotonic()>limit:
            return B
        nodes += 1
        depth_max = max(depth_max,depth)
        scores = []
        for j,(incl,exc) in events.items():
            if not (mask>>j)&1:
                continue
            ny,nx = (mask&incl).bit_count(),(mask&exc).bit_count()
            if ny and nx:
                scores.append((min(ny,nx),ny*nx,j))
        scores.sort(reverse=True)
        if not scores:
            return B
        best = None
        for _,__,j in scores[:8]:
            incl,exc = events[j]
            yes,no = mask&~incl,mask&~exc
            by,bn = bound(yes),bound(no)
            merit = (max(0,by-P)+max(0,bn-P),max(by,bn))
            if best is None or merit<best[0]:
                best = (merit,j,[(by,yes),(bn,no)])
            if merit[0]==0 or monotonic()>limit:
                break
        merit,j,children = best
        if merit[0]==0:
            return min(B,merit[1])
        return min(B,max(refine(M,U,depth+1) for U,M in sorted(children,reverse=True)))
    result = min(P,bmax) if hot else bmax
    for B,side,t,M in hot:
        U = refine(M,B,1)
        result = max(result,U)
        print((p,q),"refined",side,t,"upper",U,"nodes",nodes,"depth",depth_max,
              "sec",round(monotonic()-start,1),flush=True)
    print("Final",(p,q),"no-pin upper",max(inside,result),"product",P,
          "cached bounds",bound.cache_info(),flush=True)

solve(2,2,start+150)
solve(2,3,start+280)
```
