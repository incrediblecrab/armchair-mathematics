```python
from array import array
from functools import cache
from itertools import combinations
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, eye, hstack

n = 13
ch = [(i,j) for i in range(n) for j in range(i+2,n) if (i,j)!=(0,n-1)]
cb = {p:1<<k for k,p in enumerate(ch)}
ear = [cb[tuple(sorted(((i-1)%n,(i+1)%n)))] for i in range(n)]
@cache
def triang(i,j):
    if j-i<=1:
        return (0,)
    return tuple(a|b|cb.get((i,k),0)|cb.get((k,j),0)
                 for k in range(i+1,j) for a in triang(i,k) for b in triang(k,j))
def em(t):
    return sum(1<<j for j,b in enumerate(ear) if t&b)
T = sorted(triang(0,12),key=em)
L = len(T)
assert L==len(set(T))==58786 and all(t.bit_count()==10 for t in T)
E = np.array(list(map(em,T)),dtype=np.uint16)
def toint(a):
    return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def unpack(x):
    return np.unpackbits(np.frombuffer(x.to_bytes((L+7)//8,"little"),np.uint8),
                         bitorder="little",count=L)
inc = [toint(np.fromiter((bool(t&(1<<k)) for t in T),np.uint8,L))
       for k in range(len(ch))]
ds = (3,4,5,6)
common = {d:{} for d in ds}
full = (1<<L)-1
for t,e in zip(T,E.tolist()):
    u,met = t,0
    while u:
        b = u & -u
        met |= inc[b.bit_length()-1]
        u ^= b
    for d in ds:
        if not t&cb[0,d]:
            c = common[d]
            c[e] = c.get(e,full) & met

def test(d):
    si = np.fromiter((bool(t&cb[0,d]) for t in T),bool,L)
    m,st,w = np.unique(E[~si],return_index=True,return_counts=True)
    A = np.stack([unpack(common[d][int(e)]) for e in m])
    O = np.minimum.reduceat(A[:,~si],st,axis=1).astype(bool)
    S = A[:,si].astype(bool)
    del A
    se = E[si]
    sig = np.column_stack((np.packbits(S.T,axis=1,bitorder="little"),
                           se.astype(np.uint8),(se>>8).astype(np.uint8)))
    _,rep,h = np.unique(sig,axis=0,return_index=True,return_counts=True)
    P = S[:,rep].T.copy()
    pm = se[rep]
    G = ~np.block([[O,P.T],[P,np.ones((len(h),len(h)),bool)]])
    assert np.array_equal(G,G.T) and not G.diagonal().any()
    mask = list(map(int,np.r_[m,pm]))
    weight = np.r_[w,h].astype(np.int64)
    v = len(weight)
    # A fan at i is disjoint from a triangulation precisely when i is an ear center.
    # Check that every fan is represented by its own weight-one vertex.
    fan = []
    for i in range(n):
        t = sum(cb[p] for p in ch if i in p)
        e = em(t)
        assert e==(1<<((i-1)%n))+(1<<((i+1)%n)) and mask.count(e)==1
        f = mask.index(e)
        assert weight[f]==1 and np.array_equal(G[f],[(s>>i)&1 for s in mask])
        fan.append(f)
    fan_graph = G[np.ix_(fan,fan)]
    assert fan_graph.sum()==26
    cap = max(s.bit_count() for s in range(1<<n)
              if not (s&(((s<<1)&8191)|(s>>12))))
    assert cap==6
    nf = weight.copy()
    nf[fan] = 0

    def reflect(e):
        return sum(1<<((d-i)%13) for i in range(13) if e>>i&1)
    lookup = {int(e):i for i,e in enumerate(m)}
    ro = np.array([lookup[reflect(int(e))] for e in m])
    lookup = {(int(e),p.tobytes()):i+len(m) for i,(p,e) in enumerate(zip(P,pm))}
    rr = np.r_[ro,[lookup[reflect(int(e)),p[ro].tobytes()] for p,e in zip(P,pm)]]
    assert np.array_equal(rr[rr],np.arange(v)) and np.array_equal(nf,nf[rr])
    assert np.array_equal(G,G[np.ix_(rr,rr)])
    _,fold = np.unique(np.minimum(rr,np.arange(v)),return_inverse=True)
    f = int(fold.max())+1
    fw = np.bincount(fold,weights=nf,minlength=f).astype(np.int64)
    def bset(xs):
        return sum(1<<int(i) for i in xs)
    adj = [bset(np.flatnonzero(row)) for row in G]
    at = [bset(i for i,s in enumerate(mask) if s>>j&1) for j in range(n)]
    exact = [0]*8192
    for i,s in enumerate(mask):
        exact[s] |= 1<<i
    D = array('H')
    path = []
    def walk(left,ok):
        if left.bit_count()<=3:
            q = ok & exact[left]
            while q:
                b = q & -q
                q -= b
                D.extend(path+[b.bit_length()-1]+[v]*(5-len(path)))
            return
        q = ok & at[(left&-left).bit_length()-1]
        while q:
            b = q & -q
            q -= b
            i = b.bit_length()-1
            r = left ^ mask[i]
            if not r:
                D.extend(path+[i]+[v]*(5-len(path)))
            elif r.bit_count()>=2:
                path.append(i)
                walk(r,ok&adj[i])
                path.pop()
    walk(8191,(1<<v)-1)
    C = np.frombuffer(D,dtype=np.uint16).reshape(-1,6)
    H = np.r_[fold,f].astype(np.uint16)[C]
    count = len(C)
    rng = np.random.default_rng(413+d)
    perm = rng.permutation(count)
    used = np.zeros(count,bool)
    used[perm[:2400]] = True
    for j in range(6):
        ix = perm[np.argsort(H[perm,j],kind="stable")]
        vals = H[ix,j]
        starts = np.flatnonzero(np.r_[True,vals[1:]!=vals[:-1]])
        for s,t in zip(starts,np.r_[starts[1:],count]):
            if vals[s]!=f:
                used[ix[s:min(s+3,t)]] = True
    ids = np.flatnonzero(used)
    den = 1<<24
    for it in range(20):
        sub = H[ids]
        ci,sj = np.nonzero(sub!=f)
        A = coo_matrix((np.ones(len(ci)),(sub[ci,sj],ci)),shape=(f,len(ids))).tocsc()
        B = hstack([A,eye(f,format="csc")],format="csc")
        sol = linprog(np.ones(B.shape[1]),A_ub=-B,b_ub=-fw,bounds=(0,None),
                      method="highs-ipm",options={"time_limit":20})
        assert sol.success,sol.message
        mult = np.ceil(np.maximum(0,sol.x[:len(ids)])*den).astype(np.int64)
        nz = np.flatnonzero(mult)
        rows = np.vstack([C[ids[nz]],np.r_[rr,v][C[ids[nz]]]])
        coeff = np.tile(mult[nz],2)
        hit = np.zeros(v+1,dtype=np.int64)
        for row,k in zip(rows,coeff):
            u = row[row!=v]
            assert G[np.ix_(u,u)].sum()==len(u)*(len(u)-1)
            np.add.at(hit,u,k)
        deficit = np.maximum(0,2*den*nf-hit[:v])
        assert np.all(hit[:v]+deficit>=2*den*nf)
        cost = int(coeff.sum()+deficit.sum())
        upper = cost//(2*den)
        if upper<=16794:
            break
        y = np.r_[-sol.ineqlin.marginals,0.]
        price = sum(y[H[:,j]] for j in range(6))
        ix = np.flatnonzero((~used)&(price>1+1e-8))
        if not len(ix):
            print("nonfan relaxation stalled",d,upper,flush=True)
            return
        k = min(350,len(ix))
        new = np.unique(np.r_[ix[np.argpartition(-price[ix],k-1)[:k]],
                              rng.choice(ix,size=min(650,len(ix)),replace=False)])
        used[new] = True
        ids = np.r_[ids,new]
    assert upper==16794
    # If at most two fans are selected the cover already proves 16796.
    # Otherwise three selected fans forbid all their neighbors. Drop every
    # cover term supported entirely on forbidden vertices, then allow six fans.
    stats = []
    for triple in combinations(range(n),3):
        F = [fan[i] for i in triple]
        if fan_graph[np.ix_(triple,triple)].any():
            continue
        forbidden = G[F].any(axis=0)
        cancel = np.r_[forbidden,True][rows].all(axis=1)
        saving = int(coeff[cancel].sum()+deficit[forbidden].sum())
        stats.append(((cost-saving)//(2*den)+cap,triple,saving))
    worst = max(stats)
    failed = [(s,t) for s,t,_ in stats if s>16796]
    # Check the matching lower bound with individual Q completion.
    sel = np.flatnonzero(m&2)
    assert O[np.ix_(sel,sel)].all()
    kept = int(S[sel].all(axis=0).sum())
    x = int(w[sel].sum())
    assert x+kept==16796
    print("d",d,"Q",int(si.sum()),"nonfan cover",cost,"/",2*den,
          "at most two fans upper",upper+2,"three-fan branches",len(stats),
          "maximum upper with >=3 fans",worst[0],"worst triple",worst[1],
          "failed branches",len(failed),"first failures",failed[:12],
          "center-1 witness (outsiders, distinct neighbors, total)",
          (x,int(si.sum())-kept,x+kept),flush=True)

for d in ds:
    test(d)
```
