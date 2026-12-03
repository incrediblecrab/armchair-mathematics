```python
from collections import Counter
from functools import lru_cache
from math import comb, lcm
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching, maximum_flow

N,K,q = 511,15,109
R = int.bit_count
roots = [(0,1,3,1),(1,0,2,2),(0,1,4,0),(1,0,3,1)]
def setup(root):
    b,x,y,n = root
    U = K | (((1<<(b+x))-1)<<4)
    V = (((1<<b)-1)<<4) | (((1<<y)-1)<<(4+b+x))
    return U,V
def split(*masks):
    cells = [511]
    for s in masks:
        cells = [z for c in cells for z in (c&s,c&~s) if z]
    return cells
def sig(s,t,cc):
    return tuple((R(s&c),R(t&c)) for c in cc)
def sub(s):
    t = s
    while True:
        yield t
        if not t:
            break
        t = (t-1)&s

four = [s for s in range(512) if R(s)==4]
# A qualifying probe can be chosen as the FIRST mode. Thus *every*
# qualifying probe in a witness must belong to a surviving first orbit.
for root,opens in zip(roots,[
    [(23,22,b) for b in (101,102,103)]+[(23,7,b) for b in (101,102,103)],
    [(23,7,101),(99,98,101),(225,97,101)]]):
    cc = split(K,*setup(root))
    result = {}
    for b in set(z[2] for z in opens):
        keys = {sig(s,t,cc) for s,t,b0 in opens if b0==b}
        result[b] = len({s for s in four for t in sub(s) if sig(s,t,cc) in keys})
    print("width-117 root",root,"open probe union per rank-4 population",result,
          "required 33; closed",max(result.values())<33,flush=True)

A = np.arange(512)
rk = np.array([R(a) for a in range(512)])
lt = ((A[:,None]&A[None,:])==A[:,None]) & (A[:,None]!=A[None,:])
inc = ~(lt|lt.T)
def width(P):
    return len(P)-np.count_nonzero(maximum_bipartite_matching(
        csr_matrix(lt[np.ix_(P,P)]),perm_type="column")>=0)

@lru_cache(None)
def sh(n,k):
    if n>comb(9,k):
        return 999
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
def gaps(p):
    a,b,c,d = p
    x = b+sh(c+sh(d,6),5)
    return 126-x,84-a-sh(x,4)
allp = []
for a in range(35):
    for d in range(35-a):
        for b in range(q-a-d+1):
            p = (a,b,q-a-b-d,d)
            if max(p[1:3])<=105 and min(gaps(p)+gaps(p[::-1]))>=0:
                allp.append(p)
allp = np.array(allp)
def profiles(P,U,V,s,t):
    caps = np.bincount(rk[P],minlength=10)[3:7]
    fixed = np.bincount(rk[[U,V]],minlength=10)[3:7]
    ps = allp[np.all((allp<=caps)&(allp>=fixed),axis=1)]
    L = len(P)
    I,J = np.nonzero(lt[np.ix_(P,P)])
    row = np.r_[I,np.full(L,2*L),np.arange(L)+L]
    col = np.r_[J+L,np.arange(L),np.full(L,2*L+1)]
    for z in [(1,0,0,0),(0,0,0,1),(1,0,0,1),(0,1,0,0),(0,0,1,0),
              (1,1,0,0),(1,0,1,0),(0,1,-1,0),(2,1,-1,-2)]:
        for sign in (-1,1):
            v = np.array(z)*sign
            for scale,base in [(1,1),(1,3),(1,8),(2,1),(1,0)]:
                w = scale*v
                w += base-min(w)
                vals = w[rk[P]-3]
                tot = int(vals.sum())
                G = csr_matrix((np.r_[np.full(len(I),tot+1),vals,vals],(row,col)),
                               shape=(2*L+2,2*L+2))
                alpha = tot-int(maximum_flow(G,2*L,2*L+1).flow_value)
                ps = ps[ps@w<=alpha]
    return [tuple(map(int,p)) for p in ps if gaps(p if t else p[::-1])[1]>=1]

def study(P,p,U,V,need=32):
    # Forbid a bonus mode's entire trace cell, even off the dominant rank.
    # An interior-only missing probe must retain both extremes.
    P = [int(a) for a in P if p[R(int(a))-3]]
    dom = 4 if p[1]>=p[2] else 5
    ds = [a for a in P if R(a)==dom]
    bit = {a:1<<i for i,a in enumerate(ds)}
    opt = sum(bit.values())
    k0 = len(ds)-p[dom-3]
    assert k0>=0
    modes = []
    for z in four:
        if z==K or not any(a&z==z for a in P) or not any(a&z==0 for a in P):
            continue
        fs = set()
        for v in sub(z):
            if v in (0,z,U&z,V&z):
                continue
            Q = [a for a in P if a&z!=v]
            cap = Counter(map(R,Q))
            if any(cap[i]<p[i-3] for i in range(3,7)):
                continue
            f = sum(bit[a] for a in ds if a&z==v)
            if R(f)<=k0:
                fs.add(f)
        if fs:
            modes.append(fs)

    # Each node relaxes the member oracle to omissions from one rank.
    # Charge every possible nonzero footprint of a probe uniformly to
    # its omitted members. An integral-scale top-k sum is a dual bound.
    # Try footprint thresholds: if cheap modes alone cannot reach need,
    # some more expensive footprint must be realized. Branch only then.
    scale = lcm(*range(1,k0+1)) if k0 else 1
    seen = set()
    deadline = monotonic()+2.1
    bestleaf = -1
    def search(H):
        nonlocal bestleaf
        if H in seen:
            return True
        if (len(seen)&31)==0 and monotonic()>deadline:
            raise TimeoutError
        seen.add(H)
        k = k0-R(H)
        residual = [{f&~H for f in fs if R(f&~H)<=k} for fs in modes]
        free = sum(0 in fs for fs in residual)
        remaining = [fs for fs in residual if fs and 0 not in fs]
        if free+len(remaining)<need:
            bestleaf = max(bestleaf,free+len(remaining))
            return True
        if free>=need:
            return False
        for threshold in sorted({k,0}|{R(f)-1 for fs in remaining for f in fs},reverse=True):
            charges = [0]*len(ds)
            anycheap = 0
            branch = set()
            for fs in remaining:
                cheap = [f for f in fs if R(f)<=threshold]
                anycheap += bool(cheap)
                # Same-probe cells are disjoint, even after deleting H.
                for f in cheap:
                    charge = scale//R(f)
                    while f:
                        a = f&-f
                        charges[a.bit_length()-1] += charge
                        f ^= a
                branch.update(f for f in fs if R(f)>threshold)
            ub = free+min(anycheap,sum(sorted(charges,reverse=True)[:k])//scale)
            if ub<need:
                if not branch:
                    bestleaf = max(bestleaf,ub)
                    return True
                minimal = []
                for f in sorted(branch,key=lambda f:(R(f),f)):
                    if not any((g&f)==g for g in minimal):
                        minimal.append(f)
                return all(search(H|f) for f in minimal)
        raise AssertionError
    try:
        status = "closed" if search(0) else "relaxation open"
    except TimeoutError:
        status = "timeout"
    return status,len(seen),k0,bestleaf

for root in roots[2:]:
    U,V = setup(root)
    base = A[inc[U]&inc[V]&(A!=K)&(A!=(511^K))&(rk>=3)&(rk<=6)]
    cc = split(K,U,V)
    reps = {}
    for s in range(512):
        if R(s)==3:
            for t in (0,s):
                if t not in (U&s,V&s):
                    reps.setdefault(sig(s,t,cc),(s,t))
    stat = Counter()
    open_cases = []
    totalnodes = 0
    maxholes = 0
    for s,t in reps.values():
        raw = base[(base&s)!=t]
        cells = split(K,U,V,s,t)
        cache = {}
        keep = []
        for av in raw:
            a = int(av)
            key = tuple(R(a&c) for c in cells)
            if key not in cache:
                cache[key] = width(raw[inc[a,raw]])>=q
            if cache[key]:
                keep.append(a)
        P = np.array(keep)
        for p in profiles(P,U,V,s,t):
            status,nodes,k,peak = study(P,p,U,V)
            stat[status] += 1
            totalnodes += nodes
            maxholes = max(maxholes,k)
            if status!="closed":
                open_cases.append((s,t,p,k,nodes))
    print("width-122 root",root,"missing-triple first orbits",len(reps),
          "profile cases",dict(stat),"dual-search nodes",totalnodes,
          "max residual dominant holes",maxholes,"open",open_cases[:24],
          "of",len(open_cases),flush=True)
```
