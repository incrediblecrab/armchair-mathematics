```python
from collections import Counter
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching, maximum_flow

# The two width-117 roots at size 109: no missing triples and at least
# 33 distinct interior-only missing four-probes are necessary (turn 5).
# Condition on one such mode and propagate each rank profile separately.
q, K, N = 109, 15, 511
R = int.bit_count
rk = [R(i) for i in range(512)]
def mask(xs):
    return sum(1 << int(x) for x in xs)
def ids(x):
    while x:
        a = x & -x
        yield a.bit_length()-1
        x ^= a
def sub(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t-1)&s
def split(cells,*masks):
    for m in masks:
        cells = [v for u in cells for v in (u&m,u&~m) if v]
    return cells
def sig(s,t,cells):
    return tuple((R(s&c),R(t&c)) for c in cells)

A = np.arange(512)
lt = ((A[:,None]&A[None,:])==A[:,None]) & (A[:,None]!=A[None,:])
inc = [mask(np.flatnonzero(row)) for row in ~(lt|lt.T)]
layers = [mask(a for a in range(512) if rk[a]==i) for i in range(10)]
allr = sum(layers[3:7])
probes = list(ids(layers[4]))
cube = {(s,t):mask(a for a in ids(allr) if a&s==t)
        for s in list(ids(layers[3]))+probes for t in sub(s)}
base_req = [cube[s,t] for s in ids(layers[3]) for t in sub(s)]
base_req += [cube[K,t] for t in sub(K)]

@lru_cache(None)
def width(P):
    av = list(ids(P))
    m = maximum_bipartite_matching(csr_matrix(lt[np.ix_(av,av)]),perm_type="column")
    return len(av)-int(np.count_nonzero(m>=0))

@lru_cache(None)
def shadow(n,k):
    if n>comb(9,k):
        return 1000
    z = 0
    for i in range(k,0,-1):
        if not n:
            break
        a = i
        while comb(a+1,i)<=n:
            a += 1
        z += comb(a,i-1)
        n -= comb(a,i)
    return z
def deficits(p):
    a,b,c,d = p
    h4 = b+shadow(c+shadow(d,6),5)
    return 126-h4,84-a-shadow(h4,4)

def profiles(P,U,V):
    av = np.array(list(ids(P)))
    ri = np.array(rk)[av]-3
    fixed = Counter([rk[U],rk[V]])
    ps = []
    for a in range(35):
        for d in range(35-a):
            for b in range(q-a-d+1):
                p = (a,b,q-a-b-d,d)
                if (max(p[1:3])<=105 and min(deficits(p)+deficits(p[::-1]))>=0
                    and all(fixed[i+3]<=v<=R(P&layers[i+3]) for i,v in enumerate(p))):
                    ps.append(p)
    ps = np.array(ps)
    L = len(av)
    I,J = np.nonzero(lt[np.ix_(av,av)])
    row = np.r_[I,np.full(L,2*L),np.arange(L)+L]
    col = np.r_[J+L,np.arange(L),np.full(L,2*L+1)]
    for z in [(1,0,0,0),(0,0,0,1),(1,0,0,1),(0,1,0,0),(0,0,1,0),
              (1,1,0,0),(1,0,1,0),(0,1,-1,0),(2,1,-1,-2)]:
        for sign in (-1,1):
            v = np.array(z)*sign
            for scale,base in [(1,1),(1,3),(1,8),(2,1),(1,0)]:
                w = scale*v
                w += base-min(w)
                vals = w[ri]
                tot = int(vals.sum())
                G = csr_matrix((np.r_[np.full(len(I),tot+1),vals,vals],(row,col)),
                               shape=(2*L+2,2*L+2))
                alpha = tot-int(maximum_flow(G,2*L,2*L+1).flow_value)
                ps = ps[ps@w<=alpha]
    return [tuple(map(int,p)) for p in ps]

def propagate(P,p,req):
    # Necessary support under the rank profile and all required traces.
    # A unique witness is forced; at a saturated rank all candidates are
    # forced. Every surviving member must individually allow each quota.
    checks = [(layers[i+3],v) for i,v in enumerate(p) if v]
    P &= sum(l for l,v in checks)
    while True:
        old = P
        forced = 0
        tight = []
        for l,v in checks:
            part = P&l
            h = R(part)-v
            if h<0:
                return 0
            if h==0:
                forced |= part
            if h<95:
                tight.append((part,v))
        for f in req:
            a = P&f
            if not a:
                return 0
            if not a&(a-1):
                forced |= a
        for a in ids(forced):
            P &= inc[a]
        if forced&~P:
            return 0
        for part,v in tight:
            for a in ids(P&~part):
                if R(inc[a]&part)<v:
                    P ^= 1<<a
        if old==P:
            return P

def run(sizes):
    start = monotonic()
    b,x,y,n = sizes
    U = K | (((1<<(b+x))-1)<<4)
    V = (((1<<b)-1)<<4) | (((1<<y)-1)<<(4+b+x))
    P = allr & inc[U] & inc[V] & ~((1<<K)|(1<<(N^K)))
    cells = split([N],K,U,V)
    P = mask(a for a in ids(P) if width(P&inc[a])>=q)
    ps = profiles(P,U,V)
    print("root",sizes,"profiles",ps,flush=True)
    modes = [(s,t) for s in probes if s!=K for t in sub(s) if t not in (0,s)
             and (U&s)!=t and (V&s)!=t]
    reps = {}
    for s,t in modes:
        reps.setdefault(sig(s,t,cells),(s,t))
    stat = Counter()
    open_cases = []
    maxUB = -1
    for s,t in reps.values():
        cc = split(cells,s,t)
        req = base_req+[1<<U,1<<V,cube[s,0],cube[s,s]]
        raw = P&~cube[s,t]
        for p in ps:
            Q = propagate(raw,p,req)
            if not Q or width(Q)<q:
                stat["first infeasible"] += 1
                continue
            # Verify compatibility with a SECOND explicit interior-only
            # mode. Cache by the stabilizer of the first mode and witnesses.
            cache = {}
            groups = {}
            for z,v in modes:
                if z==s:
                    continue
                key = sig(z,v,cc)
                if key not in cache:
                    X = propagate(Q&~cube[z,v],p,req+[cube[z,0],cube[z,z]])
                    cache[key] = bool(X) and width(X)>=q
                if cache[key]:
                    groups.setdefault(z,[]).append(v)
            ub = 1+len(groups)
            for i,num in enumerate(p,3):
                if not num:
                    continue
                rankQ = Q&layers[i]
                holes = R(rankQ)-num
                charges = Counter()
                free = 1
                for z,vs in groups.items():
                    fs = [cube[z,v]&rankQ for v in vs]
                    if not all(fs):
                        free += 1
                        continue
                    # Distinct cells of a probe are disjoint. Spreading one
                    # unit over the cell of each possible mode bounds its
                    # payoff by charges to omitted members of this rank.
                    for f in fs:
                        assert 2520%R(f)==0
                        price = 2520//R(f)
                        for a in ids(f):
                            charges[a] += price
                bound = free+sum(sorted(charges.values(),reverse=True)[:holes])//2520
                ub = min(ub,bound)
            maxUB = max(maxUB,ub)
            if ub<33:
                stat["companion/dual exclusion"] += 1
            else:
                stat["open"] += 1
                open_cases.append((s,t,p,ub))
    print("first mode orbits",len(reps),"counts",dict(stat),
          "largest companion UB incl first",maxUB,"open",open_cases[:24],
          "total open",len(open_cases),"seconds",round(monotonic()-start,1),flush=True)

for sizes in [(0,1,3,1),(1,0,2,2)]:
    run(sizes)
```
