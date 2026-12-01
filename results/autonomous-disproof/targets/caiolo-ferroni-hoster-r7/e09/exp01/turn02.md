```python
from itertools import permutations, product, combinations
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic
import numpy as np
from scipy.sparse import csr_matrix
import sympy as sp

start = monotonic()
pairs = list(product(range(1,8), repeat=2))
def dot(u,v):
    return (u & v).bit_count() & 1
def tensor(u,v):
    return sum(v << (3*i) for i in range(3) if u >> i & 1)
vec = [tensor(u,v) for u,v in pairs]
hyper = [sum(1 << i for i,z in enumerate(vec) if not dot(h,z)) for h in range(512)]
gl = []
for a,b,c in permutations(range(1,8),3):
    if c != a^b:
        gl.append(tuple((a if j&1 else 0) ^ (b if j&2 else 0) ^ (c if j&4 else 0)
                        for j in range(8)))
dual = [next(q for q in gl if all(dot(p[u],q[v]) == dot(u,v)
                                   for u in (1,2,4) for v in (1,2,4))) for p in gl]
assert len(gl) == 168

def transforms(dotted):
    ps = zip(gl,dual) if dotted else product(gl,repeat=2)
    a = np.array([[(p[u]-1)*7 + q[v]-1 for u,v in pairs] for p,q in ps],
                 dtype=np.uint8)
    a = np.concatenate((a, (a % 7)*7 + a//7))
    inv = np.empty((len(a),50),dtype=np.uint8)
    inv[:,:49] = a.argsort(axis=1)
    inv[:,49] = 49
    bits = np.zeros((50,len(a)),dtype=np.uint64)
    for i in range(49):
        bits[i] = np.left_shift(np.uint64(1),a[:,i].astype(np.uint64))
    return inv,bits

def points(f):
    return [i for i in range(49) if f>>i&1]

def deletion_rows(f,stab,bits):
    # All local deletions, with a row number for their orbit under Stab(f).
    p = points(f)
    triples = np.array([D+(49,)*(3-j) for j in range(4) for D in combinations(p,j)],
                       dtype=np.uint8)
    def masks(tr):
        z = np.array([1<<i for i in range(49)]+[0],dtype=np.uint64)
        return z[tr[:,0]] | z[tr[:,1]] | z[tr[:,2]]
    m = masks(triples)
    o = np.argsort(m)
    m,tr = m[o],triples[o]
    if len(stab) <= 1:
        return m,np.arange(len(m),dtype=np.int32),m,tr
    b = np.ascontiguousarray(bits[:,stab])
    if len(m)*len(stab) < 800000:
        canonical = (b[tr[:,0]] | b[tr[:,1]] | b[tr[:,2]]).min(axis=1)
        _,ix,rows = np.unique(canonical,return_index=True,return_inverse=True)
        return m,rows.reshape(-1),m[ix],tr[ix]
    rows = np.full(len(m),-1,dtype=np.int32)
    ix = []
    for i,(p,q,r) in enumerate(tr):
        if rows[i] >= 0:
            continue
        images = np.unique(b[p] | b[q] | b[r])
        loc = np.searchsorted(m,images)
        assert np.array_equal(m[loc],images)
        rows[loc] = len(ix)
        ix.append(i)
    return m,rows,m[ix],tr[ix]

def gamma_matrix(r):
    d = r-1
    A = np.zeros((1<<d,1+d//2),dtype=np.int64)
    for s in range(1<<(d-1)):
        if s & (s<<1):
            continue
        t = ((1<<d)-1)^s
        j = t
        while True:
            A[j,s.bit_count()] += (-1)**((t^j).bit_count())
            if not j:
                break
            j = (j-1)&t
    return A

t = sp.Symbol("t")
@lru_cache(None)
def sturm(g):
    p = sp.Poly.from_list(g[::-1],t,domain=sp.QQ)
    assert not p.is_zero
    z = 0
    while not p.TC():
        p = p.exquo(sp.Poly(t,t,domain=sp.QQ))
        z += 1
    q = p.sqf_part()
    seq = q.sturm()
    def V(values):
        a = [v for v in values if v]
        return sum(u!=v for u,v in zip(a,a[1:]))
    v = tuple(V(w) for w in ([sp.sign(s.LC())*(-1)**s.degree() for s in seq],
                             [sp.sign(s.TC()) for s in seq],
                             [sp.sign(s.LC()) for s in seq]))
    return z,q.degree(),v

def census(kind):
    f0 = sum(1<<i for i,(u,v) in enumerate(pairs)
             if kind=="all" or dot(u,v)==kind)
    inv,bits = transforms(kind!="all")
    ng = len(inv)
    reg,fl,stabs = {},[],[]
    def register(f):
        code = reg.get(f)
        if code is None:
            i = len(fl)
            images = np.zeros(ng,dtype=np.uint64)
            for p in points(f):
                images |= bits[p]
            stabs.append(np.flatnonzero(images==f))
            im,gi = np.unique(images,return_index=True)
            reg.update(zip(im.tolist(),(i*ng+gi).tolist()))
            fl.append(f)
            code = reg[f]
        return divmod(code,ng)
    register(f0)
    children,rank,small = [],[],[]
    for f in fl:  # register appends newly discovered flat orbits
        cs = {f&h for h in hyper}
        k = len(cs).bit_length()-1
        assert len(cs)==1<<k
        cs.remove(f)
        rank.append(k)
        ch = defaultdict(list)
        for c in sorted(cs):
            ci,g = register(c)
            ch[ci].append(g)
        children.append(ch)
        small.append([f^c for c in cs if (f^c).bit_count()<=3])
    print("base",kind,"points",f0.bit_count(),"all base flats",len(reg),
          "flat orbits by rank",sorted(Counter(rank).items()),
          "elapsed",round(monotonic()-start,1),flush=True)
    del reg
    fs,keys,rows = {},{},{}
    for i in sorted(range(len(fl)),key=rank.__getitem__):
        f,k = fl[i],rank[i]
        keys[i],rows[i],dm,tr = deletion_rows(f,stabs[i],bits)
        n = len(dm)
        S = np.zeros((n,1<<k),dtype=np.int64)
        # Within span(f), each flag ending at rank j<k occurs in precisely
        # 2^(k-j)-1 linear hyperplanes. Count their restrictions, even when
        # the points in a hyperplane do not span that hyperplane.
        for ci,gs in children[i].items():
            b = np.array([(1<<p)&fl[ci] for p in range(49)]+[0],dtype=np.uint64)
            b = b[inv[gs]]
            masks = b[:,tr[:,0]] | b[:,tr[:,1]] | b[:,tr[:,2]]
            loc = np.searchsorted(keys[ci],masks)
            assert np.array_equal(keys[ci][loc],masks)
            ix = rows[ci][loc]
            rr = np.tile(np.arange(n,dtype=np.int32),len(gs))
            counts = csr_matrix((np.ones(ix.size,dtype=np.int64),(rr,ix.ravel())),
                                shape=(n,len(fs[ci])))
            S[:,:fs[ci].shape[1]] += counts @ fs[ci]
        S[:,0] = 1
        if k:
            for j in range(1,k):
                B = S[:,1<<(j-1):1<<j]
                mult = (1<<(k-j))-1
                assert not (B % mult).any()
                B //= mult
            spanning = np.ones(n,dtype=bool)
            for diff in small[i]:
                spanning &= (dm & diff) != diff
            S[:,1<<(k-1):] = S[:,:1<<(k-1)] * spanning[:,None]
        fs[i] = S
        if i==0:
            weights = np.bincount(rows[i], minlength=n)
            print("base",kind,"deletion orbit counts",sorted(Counter(
                  int(d).bit_count() for d in dm).items()),"labelled deletions",sum(map(int,weights)),
                  flush=True)
            for r in range(5,k+1):
                A = gamma_matrix(r)
                gam = S[:,:len(A)] @ A
                stats = Counter()
                labelled = 0
                for l,garr in enumerate(gam):
                    if not S[l,1<<(r-1)]:
                        continue
                    g = tuple(map(int,garr))
                    z,deg,v = sturm(g)
                    stats[z,deg,v] += 1
                    labelled += int(weights[l])
                    if v[0]-v[1] != deg:
                        print("HIT",kind,r,"retained",
                              [pairs[p] for p in points(f^int(dm[l]))],
                              "gamma",g,"Sturm",z,deg,v,flush=True)
                    if dm[l]==0:
                        print("undeleted",kind,r,g,(z,deg,v))
                print("base",kind,"rank",r,"orbit tests",sum(stats.values()),"labelled",labelled,
                      "Sturm histogram",dict(stats),flush=True)
    print("finished",kind,"elapsed",round(monotonic()-start,1),flush=True)

for kind in (0,1,"all"):
    census(kind)
```
