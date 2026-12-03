```python
from functools import cache
from collections import Counter
import hashlib
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

chords = [(i,j) for i in range(15) for j in range(i+2,15) if (i,j)!=(0,14)]
bit = {e:1<<k for k,e in enumerate(chords)}
@cache
def triang(i,j):
    if j-i <= 2:
        return (0,)
    ans = []
    for k in range(i+1,j):
        sides = bit.get((i,k),0) | bit.get((k,j),0)
        right = triang(k,j)
        for t in triang(i,k):
            u = t | sides
            ans.extend(u | v for v in right)
    return tuple(ans)

T = triang(0,14)
triang.cache_clear()
assert len(set(T)) == len(T) == 742900 and all(t.bit_count()==12 for t in T)
def star(e):
    return np.fromiter((i for i,t in enumerate(T) if t & bit[e]),np.int32)
A,B,C = map(star,[(1,14),(0,2),(5,7)])
assert len(A)==len(B)==len(C)==208012 and not np.intersect1d(A,B).size
mask = (1<<64)-1
lo = np.fromiter((t&mask for t in T),np.uint64,count=len(T))
hi = np.fromiter((t>>64 for t in T),np.uint64,count=len(T))

def blocks(ll,lh,rl,rh,seed):
    n = len(ll)
    rng = np.random.default_rng(seed)
    p,q = rng.permutation(n),rng.permutation(n)
    m = np.full(n,-1,np.int32)
    for s in range(0,n,384):
        x,y = p[s:s+384],q[s:s+384]
        edges = ((ll[x,None]&rl[y]) | (lh[x,None]&rh[y]))==0
        h = maximum_bipartite_matching(csr_matrix(edges),perm_type="column")
        ok = h>=0
        m[x[ok]] = y[h[ok]]
    return m

ac = np.intersect1d(A,C)
l,r = np.setdiff1d(C,ac),np.setdiff1d(A,ac)
m = blocks(lo[l],hi[l],lo[r],hi[r],67001)
assert np.all(m>=0)
ca = A.copy()
ca[np.searchsorted(A,r[m])] = l
assert np.array_equal(np.sort(ca),C)
double = np.isin(ca,B)
x,y = np.setdiff1d(B,C),np.flatnonzero(~double)
al,ah,cl,ch = lo[A],hi[A],lo[ca],hi[ca]
ul,uh = al|cl,ah|ch
m = blocks(lo[x],hi[x],ul[y],uh[y],67002)
print("first matching perfect; initial second-stage holes",sum(m<0),flush=True)

def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
def unpack(w,n):
    buf = np.frombuffer(w.to_bytes((n+7)//8,"little"),dtype=np.uint8)
    return np.flatnonzero(np.unpackbits(buf,bitorder="little",count=n))

def finish_matching(m):
    n = len(m)
    mr = np.full(n,-1,np.int32)
    ok = m>=0
    mr[m[ok]] = np.flatnonzero(ok)
    rl,rh = ul[y],uh[y]
    bad = [pack(((rl if k<64 else rh)&np.uint64(1<<(k%64)))!=0)
           for k in range(len(chords))]
    full = (1<<n)-1
    def conflict(i):
        w,v = T[x[i]],0
        while w:
            t = w & -w
            v |= bad[t.bit_length()-1]
            w ^= t
        return v
    while (m<0).any():
        roots = np.flatnonzero(m<0)
        freebits = pack(mr<0)
        unseen,front,layers = full,roots,[]
        reached = (m<0)
        while True:
            missed = unseen
            for i in front:
                missed &= conflict(i)
                if not missed:
                    break
            nxt = unseen ^ missed
            if not nxt:
                z = np.flatnonzero(reached)
                non = full
                for i in z:
                    non &= conflict(i)
                assert non==unseen
                assert len(z)-(full^unseen).bit_count()==len(roots)
                print("exact Hall sizes",len(z),(full^unseen).bit_count(),
                      "deficit",len(roots),flush=True)
                return
            if nxt & freebits:
                layers.append(nxt & freebits)
                break
            layers.append(nxt)
            front = mr[unpack(nxt,n)]
            reached[front] = True
            unseen = missed
        last = len(layers)-1
        def dfs(i,d):
            allowed = full^conflict(i)
            while layers[d] and (d==last or layers[d+1]):
                opts = layers[d]&allowed
                if not opts:
                    break
                t = opts & -opts
                j = t.bit_length()-1
                layers[d] ^= t
                if d==last or dfs(mr[j],d+1):
                    m[i],mr[j] = j,i
                    return True
            return False
        gain = 0
        for i in roots:
            if not all(layers):
                break
            gain += dfs(i,0)
        assert gain
finish_matching(m)

ba = np.full(len(A),-1,np.int32)
ba[double] = ca[double]
ok = m>=0
ba[y[m[ok]]] = x[ok]
free = list(map(int,x[~ok]))
bl,bh = lo[np.maximum(ba,0)],hi[np.maximum(ba,0)]
rng = np.random.default_rng(67003)
stats = Counter()

def verify():
    assert np.array_equal(np.sort(ca),C)
    assert np.array_equal(np.sort(np.r_[ba[ba>=0],np.array(free,np.int32)]),B)
    assert np.all((A==ca) | (((al&cl)|(ah&ch))==0))
    j = np.flatnonzero(ba>=0)
    assert np.all(((al[j]&bl[j])|(ah[j]&bh[j]))==0)
    assert np.all((ba[j]==ca[j]) | (((cl[j]&bl[j])|(ch[j]&bh[j]))==0))
    assert np.array_equal(double,np.isin(ca,B))
    assert np.array_equal(double,ba==ca)
    assert len(free)==(ba<0).sum()

def put(h,b):
    ba[h],bl[h],bh[h] = b,lo[b],hi[b]

def swap(h,k):
    ca[h],ca[k] = int(ca[k]),int(ca[h])
    for i in (h,k):
        cl[i],ch[i] = lo[ca[i]],hi[ca[i]]
        ul[i],uh[i] = al[i]|cl[i],ah[i]|ch[i]

def repair(h,cap):
    # Candidate C swaps are filtered before sampling any displaced B.
    filled = (ba>=0) & ~double
    single = A[h]==ca[h]
    regular = bridge = np.empty(0,np.intp)
    if not single:
        regular = np.flatnonzero(filled & (A!=ca) &
                    (((al&cl[h])|(ah&ch[h])|(bl&cl[h])|(bh&ch[h])|
                      (cl&al[h])|(ch&ah[h]))==0))
        # Moving a B-intersection-C member as a unit changes which bins
        # are exempt from the second matching.
        bridge = np.flatnonzero(double &
                    (((al&cl[h])|(ah&ch[h])|(cl&al[h])|(ch&ah[h]))==0))
    reglo,reghi = cl[regular],ch[regular]
    bridgelo,bridgehi = al[bridge],ah[bridge]
    def place(b,j):
        u,v = lo[b],hi[b]
        if ((u&al[h])|(v&ah[h]))==0:
            if ((u&cl[h])|(v&ch[h]))==0:
                put(h,b)
                return "fixed C"
            if len(regular):
                opts = np.flatnonzero(((reglo&u)|(reghi&v))==0)
                if len(opts):
                    k = int(regular[opts[rng.integers(len(opts))]])
                    # j's bin must not change after checking the new B for j.
                    if k==j and len(opts)>1:
                        k = int(regular[opts[0] if regular[opts[0]]!=j else opts[1]])
                    if k!=j:
                        swap(h,k)
                        put(h,b)
                        return "C swap"
        if len(bridge) and ((u&cl[h])|(v&ch[h]))==0:
            opts = np.flatnonzero(((bridgelo&u)|(bridgehi&v))==0)
            if len(opts):
                k = int(bridge[opts[rng.integers(len(opts))]])
                bc = int(ca[k])
                swap(h,k)
                put(h,bc)
                put(k,b)
                double[h],double[k] = True,False
                return "BC transfer"
        return None

    order = rng.permutation(len(free))
    for fi in order[:max(40,cap)]:
        kind = place(free[fi],-1)
        if kind:
            free.pop(int(fi))
            stats["direct "+kind] += 1
            return True

    potential = (((bl&al[h])|(bh&ah[h]))==0)
    if len(bridge):
        potential |= (((bl&cl[h])|(bh&ch[h]))==0)
    js = np.flatnonzero(filled & potential)
    jl,jh = ul[js],uh[js]
    for fi in order[:cap]:
        f = free[fi]
        opts = js[((jl&lo[f])|(jh&hi[f]))==0]
        for j in rng.choice(opts,size=min(cap,len(opts)),replace=False):
            kind = place(int(ba[j]),j)
            if kind:
                put(j,f)
                free.pop(int(fi))
                stats["B move + "+kind] += 1
                return True
    return False

verify()
for p,cap in enumerate((8,24,64,160),1):
    if not free:
        break
    for tick,h in enumerate(rng.permutation(np.flatnonzero(ba<0)),1):
        repair(int(h),cap)
        if tick%150==0:
            print("pass",p,"tried",tick,"remaining",len(free),flush=True)
    verify()
    print("verified pass",p,"remaining",len(free),"repairs",dict(stats),flush=True)

if free:
    holes = np.flatnonzero(ba<0)
    print("residual",len(free),"singleton holes",int((A[holes]==ca[holes]).sum()),
          "first residual (A,C) IDs",list(zip(A[holes[:12]].tolist(),ca[holes[:12]].tolist())),
          "free B IDs",free[:12])
else:
    table = np.column_stack((A,ba,ca)).astype("<i4")
    hist = Counter()
    for i,j,k in table:
        d = len({i,j,k})
        assert (T[i]|T[j]|T[k]).bit_count()==12*d
        hist[d] += 1
    union = np.unique(table)
    assert np.array_equal(union,np.union1d(np.union1d(A,B),C))
    assert len(union)==sum(d*v for d,v in hist.items())
    print("VERIFIED PARTITION",len(table),"histogram",dict(hist),
          "distinct",len(union),"table sha256",hashlib.sha256(table.tobytes()).hexdigest())
```
