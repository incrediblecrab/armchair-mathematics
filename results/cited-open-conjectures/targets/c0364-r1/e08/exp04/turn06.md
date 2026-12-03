```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from time import monotonic
import numpy as np

def cell_count(l, m, n, stop):
    if any(a > b for a,b in zip(l,n)) or sum(l)+sum(m) != sum(n):
        return 0
    cells = [(i,j) for i in range(len(n)) for j in range(n[i]-1,l[i]-1,-1)]
    used, tab = [0]*len(m), {}
    def go(k):
        if k == len(cells):
            return 1
        i,j = cells[k]
        ans = 0
        for a in range(tab.get((i-1,j),-1)+1, min(i,tab.get((i,j+1),i))+1):
            if used[a] == m[a] or (a and used[a] == used[a-1]):
                continue
            used[a] += 1
            tab[i,j] = a
            ans += go(k+1)
            del tab[i,j]
            used[a] -= 1
            if ans >= stop:
                return stop
        return ans
    return go(0)

def horn():
    A,K = [],[]
    for r in range(1,8):
        S = list(combinations(range(8),r))
        parts = {I:tuple(x-j for j,x in reversed(list(enumerate(I)))) for I in S}
        pre = {I:tuple(sum(x<=j for x in I) for j in range(7)) for I in S}
        by = defaultdict(list)
        for U in S:
            by[sum(parts[U])].append(U)
        for I,J in product(S,repeat=2):
            for U in by[sum(parts[I])+sum(parts[J])]:
                if cell_count(parts[I],parts[J],parts[U],2) == 1:
                    A.append([a-b for V in (I,J) for a,b in zip(pre[V],pre[U])])
                    K.append([i in U for i in range(8)])
    A,K = (np.array(x,dtype=np.int32) for x in (A,K))
    assert len(A)==8499 and A.min()==0
    return A,K

def deficit(s,t):
    return (0,s,2,3,t,3,2,s,0)

def path_hist(s,t):
    d = deficit(s,t)
    @lru_cache(None)
    def transitions(i,old):
        ans = []
        for v in product(*(range(min(d[i],x)+1) for x in old)):
            if sum(v) > d[i]:
                continue
            q = v+(d[i]-sum(v),)
            row = tuple(a-b for a,b in zip(old,v))
            ballot = tuple(a-b for a,b in zip(old,q[1:]))
            ans.append((q,row,ballot))
        return ans
    P = Counter()
    def go(i,old,above,L,B):
        if i==9:
            P[L+B] += 1
            return
        for q,row,ballot in transitions(i,old):
            req = max([0]+[sum(row[:k])-sum(above[:k-1]) for k in range(1,i)])
            go(i+1,q,row,L+((req,) if i>=2 else ()),
               tuple(map(max,zip(B,ballot)))+B[len(ballot):])
    go(1,(),(),(),(0,)*7)
    return P

def constants(s,t):
    d = np.array(deficit(s,t),dtype=np.int32)
    e = max(t-6,0)
    h = K@np.diff(d)+e*(A[:,3]+A[:,10])
    n = np.diff(d,n=2)
    n[3] += 2*e
    return h,n

def asbits(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

def wall(mask):
    return sum(all(mask & (1<<j) for j in range(a,b))
               for a in range(7) for b in range(a+1,8))

BITS = 1 << np.arange(7,dtype=np.int32)
W = np.array([wall(j) for j in range(128)],dtype=np.int16)
A,K = horn()

def run(s,t,tail):
    start = monotonic()
    P = path_hist(s,t)
    Q = np.array(list(P),dtype=np.int32)
    w = np.array(list(P.values()),dtype=np.uint16)
    assert sum(map(int,w)) < 65536
    cap = Q.max(axis=0)
    assert np.array_equal(cap[:7],cap[7:])
    dims = tuple(int(k)+1 for k in cap[:7])
    X = np.array(list(product(*(range(k) for k in dims))),dtype=np.int32)
    G = X+64*(X==cap[:7]).astype(np.int32)
    N = len(X)
    T = t+64*int(tail)
    h,n = constants(s,T)
    h0,n0 = constants(s,t)
    if tail:
        h1,n1 = constants(s,t+1)
        assert np.all(h1>=h0) and np.all(n1>=n0)
        assert np.array_equal(h-h0,64*(h1-h0)) and np.array_equal(n-n0,64*(n1-n0))
    assert min(h0)+64 >= s and min(n0)+64 > 0
    E = np.eye(7,dtype=np.int32)
    C = np.vstack((A,np.hstack((E,E))))
    rhs = np.r_[s-h,-n]
    # Only deduplicate identical clipped inequalities; no LP or tolerance.
    active = {(tuple(map(int,np.minimum(v,b))),int(b)) for v,b in zip(C,rhs) if b>0}
    C = np.array([v for v,b in sorted(active)],dtype=np.int32)
    rhs = np.array([b for v,b in sorted(active)],dtype=np.int32)
    left,right = G@C[:,:7].T,G@C[:,7:].T
    masks = [[asbits(right[:,j]>=k) for k in range(int(b)+1)] for j,b in enumerate(rhs)]
    actual = G.copy()
    actual[:,3] += max(T-6,0)
    cost = W[(actual==0)@BITS]
    # These are upper bounds from recounted witnesses, not search cutoffs.
    upper = 15 if s==1 else {4:97,5:140,6:116}[t]
    best = [upper,upper]
    witnesses = [None,None]
    counts = [0,0]
    idx = 0
    for x,y in product(range(dims[0]),range(dims[1])):
        buf = np.zeros(dims[2:]+dims,dtype=np.uint16)
        keep = (Q[:,0]<=x)&(Q[:,1]<=y)
        np.add.at(buf,tuple(Q[keep,2:].T),w[keep])
        for j in range(buf.ndim):
            np.cumsum(buf,axis=j,dtype=np.uint16,out=buf)
        for v in buf.reshape(-1,N):
            i = idx
            idx += 1
            allowed = asbits(v <= max(best))
            if not allowed:
                continue
            for j in np.flatnonzero(left[i]<rhs):
                allowed &= masks[j][rhs[j]-left[i,j]]
                if not allowed:
                    break
            if not allowed:
                continue
            ys = np.flatnonzero(np.unpackbits(
                np.frombuffer(allowed.to_bytes((N+7)//8,"little"),dtype=np.uint8),
                bitorder="little")[:N])
            ng = G[i]+G[ys]+n
            assert np.min(ng)>=0
            nc = W[(ng==0)@BITS]
            ok = (nc<=9)&(cost[i]<=9)&(cost[ys]<=9)&(nc+cost[i]+cost[ys]<=13)
            for k,sub in enumerate((ys,ys[ok])):
                if not len(sub):
                    continue
                z = int(v[sub].min())
                if z>best[k]:
                    continue
                if z<best[k]:
                    best[k],counts[k],witnesses[k] = z,0,None
                hits = sub[v[sub]==z]
                counts[k] += len(hits)
                if witnesses[k] is None:
                    witnesses[k] = (i,int(hits[0]))
    assert idx==N
    triples = []
    for k,ij in enumerate(witnesses):
        assert ij is not None
        i,j = ij
        g = np.r_[G[i],G[j]]
        lo = np.r_[X[i],X[j]]
        def accepts(u):
            hc,nc = constants(s,u)
            if np.min(A@g+hc)<s:
                return False
            v = g[:7]+g[7:]+nc
            if np.min(v)<0:
                return False
            a,b = g[:7].copy(),g[7:].copy()
            a[3] += max(u-6,0)
            b[3] += max(u-6,0)
            ws = [int(W[(z==0)@BITS]) for z in (a,b,v)]
            return k==0 or (max(ws)<=9 and sum(ws)<=13)
        u = next(u for u in range(t,T+1) if accepts(u))
        for j in range(14):
            while g[j]>lo[j]:
                g[j] -= 1
                if not accepts(u):
                    g[j] += 1
                    break
        g[[3,10]] += max(u-6,0)
        l,m = [tuple(sum(map(int,z[j:])) for j in range(8)) for z in (g[:7],g[7:])]
        d = deficit(s,u)
        nu = tuple(a+b+d[j]-d[j+1] for j,(a,b) in enumerate(zip(l,m)))
        assert cell_count(l,m,nu,best[k]+1)==best[k]
        triples.append((u,l,m,nu))
    print("s",s,"t",">=6" if tail else t,
          "min[Horn_only,Horn_and_costs]; no middle-rank filter",best,
          "attaining_cells",counts,"recounted_witnesses",triples,
          "seconds",round(monotonic()-start,2),flush=True)

for s in (1,2):
    for t,tail in ((4,False),(5,False),(6,False),(6,True)):
        run(s,t,tail)
```
