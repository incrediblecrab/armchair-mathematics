```python
import itertools as it
import math
import time
from collections import Counter
import numpy as np

def cell_lr(lam, mu, nu, cap=2):
    if sum(lam) + sum(mu) != sum(nu) or any(x > y for x,y in zip(lam,nu)):
        return 0
    cells = [(r,c) for r in range(len(nu)) for c in range(nu[r]-1,lam[r]-1,-1)]
    used, filled = [0]*len(mu), {}
    def go(t):
        if t == len(cells):
            return 1
        r,c = cells[t]
        ans = 0
        for a in range(filled.get((r-1,c),-1)+1, min(r,filled.get((r,c+1),r))+1):
            if used[a] == mu[a] or (a and used[a] >= used[a-1]):
                continue
            used[a] += 1
            filled[r,c] = a
            ans += go(t+1)
            used[a] -= 1
            del filled[r,c]
            if cap is not None and ans >= cap:
                return cap
        return ans
    return go(0)

def horns(n):
    k = n//2
    subs = [s for s in it.combinations(range(n),k) if s[0] < k <= s[-1]]
    shape = {s: tuple(v-j for j,v in reversed(list(enumerate(s)))) for s in subs}
    h = [(i,j,t) for i in subs for j in subs for t in subs
         if cell_lr(shape[i],shape[j],shape[t]) == 1]
    return np.asarray(h).transpose(1,0,2)

def model(blocks):
    n = sum(blocks)
    block = [h for h,size in enumerate(blocks) for _ in range(size)]
    edges = list(it.combinations(range(n),2))
    E = dict(zip(edges,np.eye(len(edges),dtype=int)))
    ext = [(i,j) for i,j in edges if block[i] != block[j]]
    lng = [(i,j) for i,j in edges if block[i] == block[j] and j == i+2]
    S = np.zeros((len(edges),n-1),dtype=int)
    C = np.zeros((len(edges),len(ext)),dtype=int)
    U = np.zeros((len(edges),len(lng)),dtype=int)
    for mat,pairs in ((C,ext),(U,lng)):
        for t,edge in enumerate(pairs):
            mat[edges.index(edge),t] = 1
    for t in range(1,n):
        if block[t-1] == block[t]:
            h = edges.index((t-1,t))
            S[h,t-1] = 1
            C[h] = [-int(i<t<=j) for i,j in ext]
            U[h] = [-int(i<t<=j) for i,j in lng]
    H, gap = [], []
    def add(row,col=-1):
        H.append(row)
        gap.append(col)
    for i,j in edges:
        if block[i] == block[j]:
            add(-E[i,j])
    for j in range(1,n):
        for a in range(j):
            add(sum(E[i,j] for i in range(a+1)) -
                sum(E[i,j-1] for i in range(a)),j-1)
    for i in range(n-1):
        for b in range(i+1,n):
            add(sum(E[i,j] for j in range(b,n)) -
                sum(E[i+1,j] for j in range(b+1,n)),n-1+i)
    H = np.array(H)
    gaps = np.zeros((len(H),2*(n-1)),dtype=int)
    for row,col in enumerate(gap):
        if col >= 0:
            gaps[row,col] = 1
    G,V,K = H@C,H@U,np.column_stack((-H@S,gaps))
    assert np.all(np.abs(V).sum(axis=1)<=1)
    return G,V,K

def sample(blocks,d):
    n = sum(blocks)
    rng = np.random.default_rng(20261204+10*int("".join(map(str,blocks)))+d)
    fixed = np.cumsum(blocks)[:-1]-1
    binary = np.array(list(it.product((0,1),repeat=2*(n-1))))
    s0 = np.ones((len(binary),n-1),dtype=int)
    s0[:,fixed] = d
    s = rng.integers(1,6,size=(8192,n-1))
    s[:,fixed] = d
    l,m = rng.choice([0,0,1,1,2,3,4,5],size=(2,len(s),n-1))
    pad = np.pad(s,((0,0),(1,1)))
    need = np.maximum(0,2*s-pad[:,:-2]-pad[:,2:]-l-m)
    side = rng.integers(2,size=s.shape)
    l += side*need
    m += (1-side)*need
    P = np.unique(np.vstack((np.column_stack((s0,binary)),np.column_stack((s,l,m)))),axis=0)
    s,l,m = np.split(P,3,axis=1)
    z = np.zeros((len(P),1),dtype=int)
    L,B = [np.column_stack((a[:,::-1].cumsum(axis=1)[:,::-1],z)) for a in (l,m)]
    pad = np.column_stack((z,s,z))
    N = L+B+pad[:,:-1]-pad[:,1:]
    valid = (N >= L).all(axis=1) & (np.diff(N,axis=1)<=0).all(axis=1)
    return P[valid],np.stack((L,B,N),axis=1)[valid]

def comp(t,n):
    for bars in it.combinations(range(t+n-1),n-1):
        ends = (-1,)+bars+(t+n-1,)
        yield tuple(b-a-1 for a,b in zip(ends,ends[1:]))

def patterns(blocks,t):
    if len(blocks)==2:
        return np.array(list(comp(t,math.prod(blocks))))
    return np.array([a+(z,)+b for z in range(t+1)
                     for a in comp(t-z,3) for b in comp(t-z,3)])

def direct(data,blocks,d,P,m):
    G,V,K = data
    X = patterns(blocks,m*d)
    delta = (X@G.T).astype(np.int32)
    b = (m*(P@K.T)).astype(np.int32)
    groups = [~V.any(axis=1)]+[v==sign for v in V.T for sign in (-1,1)]
    ds = [np.ascontiguousarray(delta[:,g]) for g in groups]
    step = max(1,min(128,1000000//(len(X)*max(g.sum() for g in groups))))
    ans = []
    for start in range(0,len(P),step):
        R = b[start:start+step]
        def slack(i):
            return np.ascontiguousarray(R[:,groups[i]])[:,None,:]-ds[i][None,:,:]
        ways = (slack(0)>=0).all(axis=2).astype(np.int64)
        for j in range(V.shape[1]):
            ways *= np.maximum(0,1+slack(1+2*j).min(axis=2)+slack(2+2*j).min(axis=2))
        ans.extend(ways.sum(axis=1).tolist())
    return np.asarray(ans)

def projected(data):
    G,V,K = data
    zero = ~V.any(axis=1)
    def eliminate(mat):
        rows = [mat[zero]]
        for v in V.T:
            low,high = mat[v==-1],mat[v==1]
            rows.append((low[:,None,:]+high[None,:,:]).reshape(-1,mat.shape[1]))
        return np.vstack(rows)
    return eliminate(G),eliminate(K)

def stretch(data,proj,blocks,d,p,scales):
    G,V,K = data
    A,Q = proj
    A,B = A.copy(),Q@p
    ends = len(blocks)==3
    groups = [[0,1,2],[4,5,6]] if ends else [list(range(G.shape[1]))]
    Z = A[:,3].copy() if ends else np.zeros(len(A),dtype=int)
    maxsum = np.zeros(len(A),dtype=int)
    for g in groups:
        a = A[:,g].min(axis=1)
        A[:,g] -= a[:,None]
        B -= d*a
        if ends:
            Z -= a
        maxsum += A[:,g].max(axis=1)
    keep = d*(np.maximum(maxsum,Z) if ends else maxsum)>B
    cols = sum(groups,[])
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
    pending = [list(g) for g in groups]
    scales = np.asarray(scales,dtype=int)
    if ends:
        M = np.repeat(scales,d*scales+1)
        z = np.concatenate([np.arange(d*m+1) for m in scales])
    else:
        M,z = scales.copy(),np.zeros_like(scales)
    X = np.zeros((len(M),G.shape[1]),dtype=int)
    if ends:
        X[:,3] = z
    rem = np.tile((M*d-z)[:,None],(1,len(groups)))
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
        if not len(ix):
            return np.zeros(len(scales),dtype=int)
        x = lo[ix]+np.arange(len(ix))-(lengths.cumsum()-lengths)[ix]
        M,X,rem = M[ix],X[ix],rem[ix]
        slack = slack[ix]-x[:,None]*A[:,j]
        X[:,j] = x
        rem[:,h] -= x
    assert (rem==0).all() and (slack>=0).all()
    rhs = M[:,None]*(K@p)-X@G.T
    assert (rhs[:,~V.any(axis=1)]>=0).all()
    ways = np.ones(len(M),dtype=np.int64)
    for v in V.T:
        length = 1+rhs[:,v==1].min(axis=1)+rhs[:,v==-1].min(axis=1)
        assert (length>=1).all()
        ways *= length
    ans = np.zeros(max(scales)+1,dtype=np.int64)
    np.add.at(ans,M,ways)
    return ans[scales]

def newton(F):
    row = list(map(int,F))
    c = []
    while row:
        c.append(row[0])
        row = [y-x for x,y in zip(row,row[1:])]
    while len(c)>1 and c[-1]==0:
        c.pop()
    return tuple(c)

start = time.monotonic()
for blocks,d in [((3,3),1),((2,3),1),((1,3,1),1),((3,3),2),((2,3),2)]:
    n = sum(blocks)
    P,T = sample(blocks,d)
    nvalid = len(P)
    data = model(blocks)
    proj = projected(data)
    retain = direct(data,blocks,d,P,1)==3
    P,T = P[retain],T[retain]
    f2 = direct(data,blocks,d,P,2)
    I,J,H = horns(n)
    hs = T[:,0,I].sum(axis=2)+T[:,1,J].sum(axis=2)-T[:,2,H].sum(axis=2)
    assert (hs>=0).all()
    D = math.comb(n-1,2)
    hist,wall = Counter(),Counter()
    examples = {}
    for i,p in enumerate(P):
        F = stretch(data,proj,blocks,d,p,range(D+1))
        assert F[:3].tolist()==[1,3,int(f2[i])],(blocks,d,T[i].tolist(),F)
        c = newton(F)
        hist[c] += 1
        where = np.flatnonzero(hs[i]==0)
        if len(where):
            wall[c] += 1
            h = where[0]
            examples.setdefault(c,(T[i].tolist(),[a[h].tolist() for a in (I,J,H)],F.tolist()))
        if c not in ((1,2),(1,2,1)):
            for m in range(2,2*D+2):
                v = sum(a*math.comb(m,j) for j,a in enumerate(c) if j<=m)
                if v not in (2*m+1,math.comb(m+2,2)):
                    actual = int(stretch(data,proj,blocks,d,p,[m])[0])
                    assert v==actual
                    print("CANDIDATE",blocks,d,"triple",T[i].tolist(),"cuts",p[:n-1].tolist(),
                          "M",m,"F(1),F(M)",3,actual,"Newton",c,flush=True)
                    raise SystemExit
    print(blocks,d,"valid",nvalid,"F1=3",len(P),"scales 0..",D,
          "Newton histogram",dict(hist),"mixed equality histogram",dict(wall),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    for c,ex in examples.items():
        print("mixed-equality example: triple, zero-based Horn subsets, exact counts",ex,flush=True)
```
