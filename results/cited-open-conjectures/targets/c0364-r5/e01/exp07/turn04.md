```python
import itertools as it
import math
import time
from collections import Counter
import numpy as np

def setup(blocks):
    n = sum(blocks)
    ids = [b for b,k in enumerate(blocks) for _ in range(k)]
    edges = list(it.combinations(range(n),2))
    E = dict(zip(edges,np.eye(len(edges),dtype=int)))
    ext = [e for e in edges if ids[e[0]] != ids[e[1]]]
    lng = [e for e in edges if ids[e[0]] == ids[e[1]] and e[1]-e[0] == 2]
    S = np.zeros((len(edges),n-1),dtype=int)
    C = np.zeros((len(edges),len(ext)),dtype=int)
    U = np.zeros((len(edges),len(lng)),dtype=int)
    for mat,pairs in ((C,ext),(U,lng)):
        for t,e in enumerate(pairs):
            mat[edges.index(e),t] = 1
    for t in range(1,n):
        if ids[t-1] == ids[t]:
            h = edges.index((t-1,t))
            S[h,t-1] = 1
            C[h] = [-int(i<t<=j) for i,j in ext]
            U[h] = [-int(i<t<=j) for i,j in lng]
    H,gap = [],[]
    def add(a,col=-1):
        H.append(a)
        gap.append(col)
    for e in edges:
        if e not in ext:
            add(-E[e])
    for j in range(1,n):
        for a in range(j):
            add(sum(E[i,j] for i in range(a+1)) -
                sum(E[i,j-1] for i in range(a)),j-1)
    for i in range(n-1):
        for b in range(i+1,n):
            add(sum(E[i,j] for j in range(b,n)) -
                sum(E[i+1,j] for j in range(b+1,n)),n-1+i)
    H,gap = np.asarray(H),np.asarray(gap)
    gaps = np.zeros((len(H),2*(n-1)),dtype=int)
    ix = np.flatnonzero(gap>=0)
    gaps[ix,gap[ix]] = 1
    G,V,K = H@C,H@U,np.column_stack((-H@S,gaps))
    assert (np.abs(V).sum(axis=1)<=1).all()
    def eliminate(mat):
        rows = [mat[~V.any(axis=1)]]
        for v in V.T:
            rows.append((mat[v==-1][:,None,:]+mat[v==1][None,:,:]).reshape(-1,mat.shape[1]))
        return np.vstack(rows)
    return (H,gap,S,C,U),(G,V,K,eliminate(G),eliminate(K))

def comp(t,n):
    for bars in it.combinations(range(t+n-1),n-1):
        ends = (-1,)+bars+(t+n-1,)
        yield tuple(b-a-1 for a,b in zip(ends,ends[1:]))

def patterns(blocks,t):
    if len(blocks)==2:
        return np.array(list(comp(t,math.prod(blocks))))
    return np.array([a+(z,)+b for z in range(t+1)
                     for a in comp(t-z,3) for b in comp(t-z,3)])

def flow_table(raw,blocks,s,X):
    H,gap,S,C,U = raw
    # All off-diagonal flows with these cuts, prior to imposing boundary gaps.
    us = np.array(list(it.product(range(max(s)+1),repeat=U.shape[1])))
    flows = ((S@s + X@C.T)[:,None,:]+(us@U.T)[None,:,:]).reshape(-1,len(S))
    flows = flows[(flows>=0).all(axis=1)]
    vals = flows@H.T
    req = np.column_stack([np.maximum(0,vals[:,gap==j].max(axis=1))
                           for j in range(2*len(s))])
    # Each gap bound is redundant past the corresponding prefix cut,
    # including at all scales, since any incoming or outgoing sum there
    # is bounded by the flow through that cut.
    assert (req<=np.tile(s,2)).all()
    return flows,req

def curve(engine,blocks,d,p,D):
    G,V,K,A0,Q = engine
    A,B = A0.copy(),Q@p
    ends = len(blocks)==3
    gs = [[0,1,2],[4,5,6]] if ends else [list(range(G.shape[1]))]
    Z = A[:,3].copy() if ends else np.zeros(len(A),dtype=int)
    mx = np.zeros(len(A),dtype=int)
    for g in gs:
        a = A[:,g].min(axis=1)
        A[:,g] -= a[:,None]
        B -= d*a
        if ends:
            Z -= a
        mx += A[:,g].max(axis=1)
    keep = d*(np.maximum(mx,Z) if ends else mx)>B
    cols = sum(gs,[])
    normals,inv = np.unique(np.column_stack((A[keep][:,cols],Z[keep])),axis=0,return_inverse=True)
    tight = np.full(len(normals),10**8,dtype=int)
    np.minimum.at(tight,inv.ravel(),B[keep])
    A = np.zeros((len(normals),G.shape[1]),dtype=int)
    A[:,cols] = normals[:,:-1]
    B,Z = tight,normals[:,-1]
    def key(j):
        a = A[:,j]
        pos = a>0
        return (int((1000*B[pos]//a[pos]).min()),-int(pos.sum())) if pos.any() else (10**7,0)
    order = sorted(cols,key=key)
    pending = [list(g) for g in gs]
    scales = np.arange(D+1)
    if ends:
        M = np.repeat(scales,d*scales+1)
        z = np.concatenate([np.arange(d*m+1) for m in scales])
    else:
        M,z = scales.copy(),np.zeros_like(scales)
    X = np.zeros((len(M),G.shape[1]),dtype=int)
    if ends:
        X[:,3] = z
    rem = np.tile((M*d-z)[:,None],(1,len(gs)))
    slack = M[:,None]*B-z[:,None]*Z
    for j in order:
        h = next(i for i,g in enumerate(pending) if j in g)
        pending[h].remove(j)
        mins = np.array([A[:,g].min(axis=1) if g else np.zeros(len(A),dtype=int) for g in pending])
        coef = A[:,j]-mins[h]
        rhs = slack-rem@mins
        lo = np.zeros(len(M),dtype=int) if pending[h] else rem[:,h].copy()
        hi = rem[:,h].copy()
        pos,neg,flat = coef>0,coef<0,coef==0
        if pos.any():
            hi = np.minimum(hi,(rhs[:,pos]//coef[pos]).min(axis=1))
        if neg.any():
            lo = np.maximum(lo,(-((-rhs[:,neg])//coef[neg])).max(axis=1))
        if flat.any():
            hi[(rhs[:,flat]<0).any(axis=1)] = -1
        lengths = np.maximum(0,hi-lo+1)
        ix = np.repeat(np.arange(len(M)),lengths)
        x = lo[ix]+np.arange(len(ix))-(lengths.cumsum()-lengths)[ix]
        M,X,rem = M[ix],X[ix],rem[ix]
        slack = slack[ix]-x[:,None]*A[:,j]
        X[:,j] = x
        rem[:,h] -= x
    assert (slack>=0).all() and (rem==0).all()
    rhs = M[:,None]*(K@p)-X@G.T
    assert (rhs[:,~V.any(axis=1)]>=0).all()
    ways = np.ones(len(M),dtype=np.int64)
    for v in V.T:
        length = 1+rhs[:,v==1].min(axis=1)+rhs[:,v==-1].min(axis=1)
        assert (length>=1).all()
        ways *= length
    ans = np.zeros(D+1,dtype=np.int64)
    np.add.at(ans,M,ways)
    return ans

def triple(s,g):
    r = len(s)
    part = lambda a: np.r_[a[::-1].cumsum()[::-1],0]
    l,m = part(g[:r]),part(g[r:])
    return [l.tolist(),m.tolist(),(l+m-np.diff(np.r_[0,s,0])).tolist()]

def run(blocks,d,B):
    raw,engine = setup(blocks)
    n = sum(blocks)
    D = math.comb(n-1,2)
    M = np.arange(D+1)
    laws = {1:2*M+1, 2:(M+1)*(M+2)//2}
    X = patterns(blocks,d)
    fixed = set(np.cumsum(blocks)[:-1]-1)
    ranges = [[d] if j in fixed else range(1,B+1) for j in range(n-1)]
    totals = Counter()
    for st in it.product(*ranges):
        s = np.array(st)
        flows,req = flow_table(raw,blocks,s,X)
        shape = tuple(np.tile(s+1,2))
        ix = np.ravel_multi_index(req.T,shape)
        grid = np.bincount(ix,minlength=math.prod(shape)).reshape(shape).astype(np.int32)
        assert len(req)<2**31
        for axis in range(grid.ndim):
            np.cumsum(grid,axis=axis,out=grid)
        hits = grid==3
        tops = hits.copy()
        for axis in range(grid.ndim):
            a = np.moveaxis(tops,axis,0)
            a[:-1] &= ~np.moveaxis(hits,axis,0)[1:]
        paint = np.zeros(shape,dtype=np.uint8)
        for g in np.argwhere(tops):
            pts = flows[(req<=g).all(axis=1)]
            assert len(pts)==3
            # A collinear triple of tableau points must be equally spaced:
            # every lattice point on its segment is another valid tableau.
            collinear = (3*pts==pts.sum(axis=0)).all(axis=1).any()
            label = 1 if collinear else 2
            F = curve(engine,blocks,d,np.r_[s,g],D)
            assert F[0]==1 and F[1]==3
            if not np.array_equal(F,laws[label]):
                delta = list(map(int,F))
                coeff = []
                while delta:
                    coeff.append(delta[0])
                    delta = [y-x for x,y in zip(delta,delta[1:])]
                for m in range(2,2*D+4):
                    v = sum(c*math.comb(m,j) for j,c in enumerate(coeff) if j<=m)
                    if v not in (2*m+1,math.comb(m+2,2)):
                        actual = int(curve(engine,blocks,d,np.r_[s,g],m)[m])
                        assert actual==v
                        print("CANDIDATE",triple(s,g),"cuts",st,"F",F.tolist(),
                              "M",m,"F(M)",actual,flush=True)
                        raise SystemExit
                print("HULL SQUEEZE INCONCLUSIVE",triple(s,g),F.tolist(),flush=True)
                raise SystemExit
            paint[tuple(g)] = label
        # A smaller gap vector with F(1)=3 has exactly the same three
        # scale-one flows as a dominating maximum. Their M-fold sums give
        # the matching lower bound; monotonicity gives the upper bound.
        for axis in range(paint.ndim):
            a = np.flip(paint,axis=axis)
            np.bitwise_or.accumulate(a,axis=axis,out=a)
        assert np.isin(paint[hits],[1,2]).all()
        totals.update({"cuts":1,"gap_classes":grid.size,"F1=3":int(hits.sum()),
                       "maxima_interpolated":int(tops.sum()),
                       "linear":int(((paint==1)&hits).sum()),
                       "triangular":int(((paint==2)&hits).sum())})
    print("EXHAUSTIVE",blocks,"fixed deficit",d,"peripheral cuts 1..",B,
          dict(totals),"elapsed",round(time.monotonic()-start,1),flush=True)

start = time.monotonic()
for blocks,d in [((3,3),1),((2,3),1),((1,3,1),1),((3,3),2),((2,3),2)]:
    run(blocks,d,3)
```
