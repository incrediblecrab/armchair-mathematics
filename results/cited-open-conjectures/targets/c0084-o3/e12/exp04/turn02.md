```python
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np

def audit(finite):
    n = 20 if finite else 12
    A = (((2,-1,-1),(-2,2,-2),(-1,-1,2)) if finite else
         ((2,-1,-1),(-1,2,-1),(-3,-3,2)))
    rho = (1,1,1)
    def step(v,j):
        t = v[j]
        return tuple(v[i]-A[i][j]*t for i in range(3))
    def act(q,v=rho):
        for j in q:
            v = step(v,j)
        return v
    def text(q):
        return ''.join("abc"[j] for j in q) or "e"

    ID = {rho:0}
    V, W, parent, last, right = [rho], [b''], [0], [0], [[-1]*3]
    cut = [0,1]
    for h in range(n):
        for u in range(cut[h],cut[h+1]):
            for j in range(3):
                if V[u][j] <= 0:
                    continue
                a = step(V[u],j)
                v = ID.get(a)
                if v is None:
                    v = len(V)
                    ID[a] = v
                    V.append(a)
                    W.append(W[u]+bytes([j]))
                    parent.append(u)
                    last.append(j)
                    right.append([-1]*3)
                right[u][j],right[v][j] = v,u
        cut.append(len(V))
    def elem(q):
        return ID.get(act(q),-1)
    def name(v):
        return text(W[v])
    L = np.array(list(map(len,W)),dtype=np.int16)
    R = np.asarray(right,dtype=np.int32)
    pa = np.array(parent,dtype=np.int32)
    jj = np.array(last,dtype=np.int8)
    del right
    N = len(W)
    down = [np.empty((1,0),dtype=np.int32)]
    for h in range(1,n+1):
        lo,hi = cut[h:h+2]
        d = np.empty((hi-lo,h),dtype=np.int32)
        d[:,-1] = pa[lo:hi]
        if h>1:
            d[:,:-1] = R[down[-1][pa[lo:hi]-cut[h-1]],jj[lo:hi,None]]
        assert np.all((d>=0)&(d<lo))
        down.append(d)

    a,b,c = (bytes([j]) for j in range(3))
    recipes = []
    pairs = set()
    for G in (range(cut[4]) if finite else [0]):
        g = W[G]
        r,s = (g+a+g[::-1],g+b+g[::-1]) if finite else (a,c+b+c)
        pair = (elem(r),elem(s))
        if pair in pairs:
            continue
        pairs.add(pair)
        for p in range(cut[4 if finite else 7]):
            def v(q):
                return elem(q+W[p])
            rp,sp = v(r),v(s)
            if finite:
                nonidentity = [v(q) for q in (r,s,r+s,s+r,r+s+r,s+r+s,r+s+r+s)]
                assert len(set(nonidentity+[p]))==8 and -1 not in nonidentity
                if any(L[t]<=L[p] for t in nonidentity):
                    continue
                arms,bans = (v(r+s+r),v(s+r+s)),(v(r+s+r+s),)
                edges = ((rp,v(r+s)),(sp,v(r+s)))
            else:
                if min(L[rp],L[sp])<=L[p]:
                    continue
                arms,bans = (v(r+s),v(s+r)),(v(r+s+r),v(s+r+s))
                edges = ((p,rp),(p,sp))
            recipes.append(((text(g),name(p)) if finite else (text(r),text(s),name(p)),
                            arms,bans,edges))

    # Propagate endpoint membership by covers alone, independently of
    # the subsequent subword construction of each selected lower interval.
    ends = sorted({t for _,arms,bans,_ in recipes for t in arms+bans if t>=0})
    slots = {v:divmod(i,64) for i,v in enumerate(ends)}
    mask = np.zeros(((len(ends)+63)//64,N),dtype=np.uint64)
    for v,(i,j) in slots.items():
        mask[i,v] = np.uint64(1<<j)
    for row in mask:
        for h in range(1,n+1):
            lo,hi = cut[h:h+2]
            for col in down[h].T:
                sel = L[col]==h-1
                row[lo:hi][sel] |= row[col[sel]]
    def above(v):
        if v<0:
            return False
        i,j = slots[v]
        return (mask[i]&np.uint64(1<<j))!=0
    hits = defaultdict(list)
    for i,(_,arms,bans,_) in enumerate(recipes):
        ok = above(arms[0]) & above(arms[1])
        for v in bans:
            ok = ok & np.logical_not(above(v))
        for w in np.flatnonzero(ok):
            hits[int(w)].append(i)
    print("SCOPE", "443 finite" if finite else "366 k=2, omitted low shells",
          "max_length",n,"parameters",len(recipes),"distinct_tops",len(hits),
          "truncations",sum(map(len,hits.values())),flush=True)
    del mask
    low = np.concatenate([d.ravel() for d in down[1:]])
    offsets = np.r_[0,np.cumsum(np.bincount(low,minlength=N),dtype=np.int64)]
    high = np.repeat(np.arange(N,dtype=np.int32),L)
    up = high[np.argsort(low,kind='stable')]
    del high,low

    stamp = np.full(N,-1,dtype=np.int32)
    @lru_cache(maxsize=256)
    def ideal(w):
        if not w:
            return np.array([0],dtype=np.int32)
        I = ideal(parent[w])
        stamp[I] = w
        t = R[I,last[w]]
        assert np.all(t>=0)
        return np.concatenate((I,t[stamp[t]!=w]))
    present = np.full(N,-1,dtype=np.int32)
    st = Counter()
    for w in sorted(hits):
        I = ideal(w)
        present[I] = w
        @lru_cache(None)
        def neighbors(v):
            u = up[offsets[v]:offsets[v+1]]
            return u[present[u]==w]
        @lru_cache(None)
        def degree(v):
            return len(W[v])+len(neighbors(v))
        def direct_checker():
            # Directly apply left reflection words to the points checked.
            # Every edge label occurs as a prefix-conjugate at its upper
            # endpoint, so the dictionary contains all labels needed in I_w.
            points = {rho}
            for j in W[w]:
                points |= {step(u,j) for u in points}
            assert points=={V[t] for t in I}
            labels = {}
            for u in I:
                q = W[u]
                for i,j in enumerate(q):
                    t = q[:i]+bytes([j])+q[:i][::-1]
                    labels[act(t)] = t
            @lru_cache(None)
            def check(u):
                ns = {ID[v] for t in labels.values() if (v:=act(t+W[u])) in points}
                assert len(ns)==degree(u)
                assert {v for v in ns if L[v]>L[u]}==set(neighbors(u))
                return len(ns)
            return check
        check = None
        for i in hits[w]:
            params,arms,bans,edges = recipes[i]
            assert all(present[v]==w for v in arms)
            assert all(v<0 or present[v]!=w for v in bans)
            for y,z in edges:
                if L[z]<=L[y] or present[y]!=w or present[z]!=w:
                    continue
                assert y in down[L[z]][z-cut[L[z]]]
                st["upward_pairs"] += 1
                dy,dz = degree(y),degree(z)
                assert min(dy,dz)>=L[w]
                if dy!=L[w]:
                    continue
                st["zero_y"] += 1
                if dz==L[w]:
                    continue
                st["retained"] += 1
                if check is None:
                    check = direct_checker()
                xs = [int(x) for x in down[L[y]][y-cut[L[y]]] if L[x]+1==L[y]]
                print("INCREASE",params,"w,y,z",tuple(map(name,(w,y,z))),
                      "length_w",len(W[w]),"interval_size",len(I),
                      "dy,dz",(check(y),check(z)),
                      "all_lower_covers_of_y_and_degrees",[(name(x),check(x)) for x in xs],
                      flush=True)
                for x in xs:
                    st["lower_covers"] += 1
                    if degree(x)>L[w]:
                        st["positive_x"] += 1
                        continue
                    table = [(name(v),len(W[v]),check(int(v))) for v in neighbors(x)]
                    detectors = [h-len(W[x]) for _,h,d in table if d>L[w]]
                    assert len(table)==len(W[w])-len(W[x])
                    print("ZERO_BASE",name(x),"degree",check(x),
                          "all_upward_neighbors_(word,length,degree)",table,flush=True)
                    st["rise_"+str(min(detectors)) if detectors else "COUNTEREXAMPLE"] += 1
        neighbors.cache_clear()
        degree.cache_clear()
    print("COUNTS",dict(st),flush=True)

audit(True)
audit(False)
```
