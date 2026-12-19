```python
from functools import cache
from collections import deque, Counter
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
A0,B0,C0 = map(star,[(1,14),(0,2),(5,7)])
assert len(A0)==len(B0)==len(C0)==208012 and not np.intersect1d(A0,B0).size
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

ac = np.intersect1d(A0,C0)
l,r = np.setdiff1d(C0,ac),np.setdiff1d(A0,ac)
m = blocks(lo[l],hi[l],lo[r],hi[r],67001)
assert np.all(m>=0)
A = A0.copy()
C = A.copy()
C[np.searchsorted(A,r[m])] = l
assert np.array_equal(np.sort(C),C0)
bc = np.isin(C,B0)
x,y = np.setdiff1d(B0,C0),np.flatnonzero(~bc)
cl,ch = lo[C],hi[C]
ul,uh = lo[A]|cl,hi[A]|ch
m = blocks(lo[x],hi[x],ul[y],uh[y],67002)

def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
def unpack(w,n):
    buf = np.frombuffer(w.to_bytes((n+7)//8,"little"),dtype=np.uint8)
    return np.flatnonzero(np.unpackbits(buf,bitorder="little",count=n))

def augment_to_previous_bound():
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
    while np.count_nonzero(m<0)>556:
        roots = np.flatnonzero(m<0)
        freebits = pack(mr<0)
        unseen,front,layers = full,roots,[]
        while True:
            missed = unseen
            for i in front:
                missed &= conflict(i)
                if not missed:
                    break
            nxt = unseen ^ missed
            if not nxt:
                return
            if nxt & freebits:
                layers.append(nxt & freebits)
                break
            layers.append(nxt)
            front = mr[unpack(nxt,n)]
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
augment_to_previous_bound()
B = np.full(len(A),-1,np.int32)
B[bc] = C[bc]
ok = m>=0
B[y[m[ok]]] = x[ok]
free = list(map(int,x[~ok]))
print("starting verified-matching repair with holes",len(free),flush=True)

# For each hole, leave its C in place. Independently move the loose A
# and loose B along alternating paths in two disjoint sets of full bins.
# A can move through BC doubles, B through AC doubles, and either
# can move through ordinary triples. Close both paths in the same hole.
acflag = A==C
initial_full = B>=0
ordinary = np.flatnonzero(initial_full & ~acflag & ~bc)
bcrows = np.flatnonzero(initial_full & bc)
acrows = np.flatnonzero(initial_full & acflag)
vl,vh = lo[np.maximum(B,0)]|cl,hi[np.maximum(B,0)]|ch
rng = np.random.default_rng(8152026)
def sample(arr,k):
    return arr if len(arr)<=k else rng.choice(arr,k,replace=False)

def reachable(root,pool,tokens,rl,rh,g,cap,aimed):
    rows = sample(pool,cap)
    if aimed and len(pool):
        starts = pool[((rl[pool]&lo[root])|(rh[pool]&hi[root]))==0]
        ids = tokens[pool]
        ends = pool[((lo[ids]&lo[g])|(hi[ids]&hi[g]))==0]
        rows = np.unique(np.concatenate((rows,sample(starts,cap),sample(ends,cap))))
    ids = np.r_[np.int32(root),tokens[rows]]
    # Node zero is the loose token. Node i>0 is the token originally
    # in rows[i-1]; its outgoing edges describe where it could move.
    reqlo = np.r_[np.uint64(0),rl[rows]]
    reqhi = np.r_[np.uint64(0),rh[rows]]
    parent = np.full(len(ids),-1,np.int32)
    parent[0] = 0
    todo = deque([0])
    unseen = np.arange(1,len(ids))
    while todo and len(unseen):
        i = todo.popleft()
        fits = ((reqlo[unseen]&lo[ids[i]])|(reqhi[unseen]&hi[ids[i]]))==0
        new = unseen[fits]
        parent[new] = i
        todo.extend(new)
        unseen = unseen[~fits]
    valid = np.flatnonzero((parent>=0) &
                           ((ids==g) | (((lo[ids]&lo[g])|(hi[ids]&hi[g]))==0)))
    return rows,ids,parent,valid

def shift(h,tree,end,tokens):
    rows,ids,parent,_ = tree
    tokens[h] = ids[end]
    moved = [h]
    while end:
        k = rows[end-1]
        end = parent[end]
        tokens[k] = ids[end]
        moved.append(k)
    return moved

def verify():
    assert np.array_equal(np.sort(A),A0)
    assert np.array_equal(np.sort(C),C0)
    assert np.array_equal(np.sort(np.r_[B[B>=0],np.array(free,np.int32)]),B0)
    assert np.array_equal(A==C,acflag)
    assert np.array_equal(B==C,bc)
    assert np.all(acflag | (((lo[A]&cl)|(hi[A]&ch))==0))
    j = np.flatnonzero(B>=0)
    assert np.all(((lo[A[j]]&lo[B[j]])|(hi[A[j]]&hi[B[j]]))==0)
    assert np.all(bc[j] | (((lo[B[j]]&cl[j])|(hi[B[j]]&ch[j]))==0))
    assert len(free)==np.count_nonzero(B<0)

verify()
stats = Counter()
for p,(cap,aimed,tries) in enumerate([(64,False,1),(96,True,2),(384,True,5),
                                       (1024,True,10),(2048,True,15)],1):
    if not free:
        break
    ordp = rng.permutation(ordinary)
    apool = np.r_[bcrows,ordp[::2]]
    bpool = np.r_[acrows,ordp[1::2]]
    for h in rng.permutation(np.flatnonzero(B<0)):
        g = C[h]
        at = reachable(A[h],apool[:0] if acflag[h] else apool,A,vl,vh,g,cap,aimed)
        if not len(at[3]):
            continue
        for fi in sample(np.arange(len(free)),tries):
            bt = reachable(free[fi],bpool,B,ul,uh,g,cap,aimed)
            av,bv = at[3],bt[3]
            bids = bt[1][bv]
            bl,bh = lo[bids],hi[bids]
            for ae in rng.permutation(av):
                aid = at[1][ae]
                opts = np.flatnonzero(((lo[aid]&bl)|(hi[aid]&bh))==0)
                if len(opts):
                    be = bv[opts[rng.integers(len(opts))]]
                    ma = shift(h,at,ae,A)
                    mb = shift(h,bt,be,B)
                    ul[ma],uh[ma] = lo[A[ma]]|cl[ma],hi[A[ma]]|ch[ma]
                    vl[mb],vh[mb] = lo[B[mb]]|cl[mb],hi[B[mb]]|ch[mb]
                    free.pop(int(fi))
                    stats[(len(ma)-1,len(mb)-1)] += 1
                    break
            if B[h]>=0:
                break
    verify()
    print("verified pass",p,"remaining",len(free),"path lengths",dict(stats),flush=True)

if not free:
    table = np.column_stack((A,B,C)).astype("<i4")
    table = table[np.argsort(table[:,0])]
    hist = Counter()
    for i,j,k in table:
        d = len({i,j,k})
        assert (T[i]|T[j]|T[k]).bit_count()==12*d
        hist[d] += 1
    union = np.unique(table)
    assert np.array_equal(union,np.union1d(np.union1d(A0,B0),C0))
    assert len(union)==sum(d*v for d,v in hist.items())
    print("VERIFIED PARTITION",len(table),"histogram",dict(hist),
          "distinct",len(union),"table sha256",hashlib.sha256(table.tobytes()).hexdigest())
else:
    # Distinguish an intrinsically impossible C-only member from a failure
    # of the sampled reservoir. Count ALL compatible A-B pairs for each
    # of the first remaining holes, using exact chord-incidence bitsets.
    for h in np.flatnonzero(B<0)[:6]:
        g = int(C[h])
        aa = A0[((lo[A0]&lo[g])|(hi[A0]&hi[g]))==0]
        bb = B0[((lo[B0]&lo[g])|(hi[B0]&hi[g]))==0]
        full = (1<<len(bb))-1
        bl,bh = lo[bb],hi[bb]
        bad = [pack(((bl if k<64 else bh)&np.uint64(1<<(k%64)))!=0)
               for k in range(len(chords))]
        pairs = 0
        for i in aa:
            w,v = T[i],0
            while w and v!=full:
                t = w & -w
                v |= bad[t.bit_length()-1]
                w ^= t
            pairs += (full^v).bit_count()
        print("hole A,C",int(A[h]),g,"exact |A disjoint C|, |B disjoint C|, triples",
              len(aa),len(bb),pairs,"C chords",[e for e in chords if T[g]&bit[e]],flush=True)
```
