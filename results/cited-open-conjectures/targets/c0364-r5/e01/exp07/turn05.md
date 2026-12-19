```python
import itertools as it
import math
import time
from collections import Counter
import numpy as np

def small_lr(l, m, n):
    if sum(l)+sum(m) != sum(n) or any(x>y for x,y in zip(l,n)):
        return 0
    cells = [(r,c) for r in range(len(n)) for c in range(n[r]-1,l[r]-1,-1)]
    fill, used = {}, [0]*len(m)
    def visit(t):
        if t == len(cells):
            return 1
        r,c = cells[t]
        count = 0
        for a in range(fill.get((r-1,c),-1)+1, min(r,fill.get((r,c+1),r))+1):
            if used[a] == m[a] or (a and used[a] >= used[a-1]):
                continue
            used[a] += 1
            fill[r,c] = a
            count += visit(t+1)
            del fill[r,c]
            used[a] -= 1
            if count >= 2:
                return 2
        return count
    return visit(0)

def horn_data(n,k):
    subs = [s for s in it.combinations(range(n),k) if s[0]<k<=s[-1]]
    shape = {s: tuple(v-j for j,v in reversed(list(enumerate(s)))) for s in subs}
    triples = [(i,j,h) for i in subs for j in subs for h in subs
               if small_lr(shape[i],shape[j],shape[h]) == 1]
    units = np.eye(n,dtype=int)
    normals = []
    for i,j,h in triples:
        I,J,H = [units[list(s)].sum(axis=0) for s in (i,j,h)]
        normals.append(np.r_[H[:-1]-H[1:],(I-H).cumsum()[:-1],(J-H).cumsum()[:-1]])
    normals = np.array(normals)
    assert (normals[:,n-1:] >= 0).all()
    return triples,normals

def boundary_sample(n,k,d,normals,rng):
    # Solve one mixed Horn slack equation exactly instead of hoping to hit it.
    r, N = n-1, 768
    peripheral = [j for j in range(r) if j != k-1]
    data = []
    def draw(lo, hi):
        width = np.maximum(0,hi-lo)
        u = rng.integers(6,size=lo.shape)
        near = np.minimum(width,rng.integers(3,size=lo.shape))
        return lo+np.where(u<2,near,np.where(u<4,width-near,rng.integers(width+1)))
    for normal in normals:
        s = rng.choice([1,1,2,2,3,4,5,8,13,21,34,55],size=(N,r))
        jlarge = rng.choice(peripheral,size=N)
        s[np.arange(N),jlarge] = rng.integers(8,65,size=N)
        s[:,k-1] = d
        pad = np.pad(s,((0,0),(1,1)))
        need = np.maximum(0,2*s-pad[:,:-2]-pad[:,2:])
        floor = np.tile(np.maximum(0,need-s),(1,2))
        cap = np.tile(s,(1,2))
        a = normal[r:]
        g = floor.copy()
        q = rng.integers(3,size=N)
        rem = q-s@normal[:r]-g@a
        room = cap-floor
        remaining = room@a
        good = (rem>=0)&(rem<=remaining)
        order = sorted(rng.permutation(2*r),key=lambda j:-a[j])
        for j in order:
            w = a[j]
            if not w:
                g[:,j] += draw(np.zeros(N,dtype=int),room[:,j])
                continue
            remaining -= w*room[:,j]
            lo = np.maximum(0,-((remaining-rem)//w))
            hi = np.minimum(room[:,j],rem//w)
            good &= lo<=hi
            x = draw(lo,hi)
            rem -= w*x
            g[:,j] += x
        good &= rem==0
        for j in range(r):
            missing = np.maximum(0,need[:,j]-g[:,j]-g[:,r+j])
            for h in (j,r+j):
                if a[h]==0:
                    take = np.minimum(missing,cap[:,h]-g[:,h])
                    g[:,h] += take
                    missing -= take
            good &= missing==0
        good &= (g[:,r:][:,::-1].cumsum(axis=1)[:,::-1]+pad[:,:r]>=s).all(axis=1)
        p = np.column_stack((s,g))[good]
        assert (p@normal == q[good]).all()
        data.append(p)
    return np.unique(np.vstack(data),axis=0)

def model(n,k,d):
    r = n-1
    edges = list(it.combinations(range(n),2))
    E = dict(zip(edges,np.eye(len(edges),dtype=int)))
    ext = [(i,j) for i,j in edges if i<k<=j]
    lng = [(i,j) for i,j in edges if j-i==2 and (i,j) not in ext]
    S = np.zeros((len(edges),r),dtype=int)
    C = np.zeros((len(edges),len(ext)),dtype=int)
    U = np.zeros((len(edges),len(lng)),dtype=int)
    for mat,pairs in ((C,ext),(U,lng)):
        for t,e in enumerate(pairs):
            mat[edges.index(e),t] = 1
    for t in range(1,n):
        if t!=k:
            h = edges.index((t-1,t))
            S[h,t-1] = 1
            C[h] = [-int(i<t<=j) for i,j in ext]
            U[h] = [-int(i<t<=j) for i,j in lng]
    H,gap = [],[]
    def add(row,col=-1):
        H.append(row)
        gap.append(col)
    for e in edges:
        if e not in ext:
            add(-E[e])
    for j in range(1,n):
        for a in range(j):
            add(sum(E[i,j] for i in range(a+1))-
                sum(E[i,j-1] for i in range(a)),j-1)
    for i in range(n-1):
        for b in range(i+1,n):
            add(sum(E[i,j] for j in range(b,n))-
                sum(E[i+1,j] for j in range(b+1,n)),r+i)
    H,gap = np.asarray(H),np.asarray(gap)
    gaps = np.zeros((len(H),2*r),dtype=int)
    pos = np.flatnonzero(gap>=0)
    gaps[pos,gap[pos]] = 1
    G,V,K = H@C,H@U,np.column_stack((-H@S,gaps))
    assert (np.abs(V).sum(axis=1)<=1).all()
    groups = [~V.any(axis=1)]+[v==sign for v in V.T for sign in (-1,1)]
    def project(mat):
        rows = [mat[groups[0]]]
        for j in range(V.shape[1]):
            l,h = mat[groups[1+2*j]],mat[groups[2+2*j]]
            rows.append((l[:,None,:]+h[None,:,:]).reshape(-1,mat.shape[1]))
        return np.vstack(rows)
    A,Q = project(G),project(K)
    base = A.min(axis=1)
    normals,inv = np.unique(A-base[:,None],axis=0,return_inverse=True)
    return G,K,groups,normals,inv.ravel(),Q,d*base

def small_counts(engine,P,total,m):
    G,K,groups,*_ = engine
    e = G.shape[1]
    baskets = it.combinations_with_replacement(range(e),total)
    X = np.array([np.bincount(b,minlength=e) for b in baskets])
    XG = (X@G.T).astype(np.int32)
    parts = [np.ascontiguousarray(XG[:,g]) for g in groups]
    ans = []
    block = min(192,max(1,1000000//(len(X)*max(g.sum() for g in groups))))
    for t in range(0,len(P),block):
        rhs = (m*(P[t:t+block]@K.T)).astype(np.int32)
        def slack(i):
            return np.ascontiguousarray(rhs[:,groups[i]])[:,None,:]-parts[i][None,:,:]
        ways = (slack(0)>=0).all(axis=2).astype(np.int64)
        for i in range(1,len(groups),2):
            ways *= np.maximum(0,1+slack(i).min(axis=2)+slack(i+1).min(axis=2))
        ans.extend(ways.sum(axis=1).tolist())
    return np.array(ans,dtype=np.int64)

def curve(engine,d,p,scales):
    G,K,groups,A,inv,Q,offset = engine
    tight = np.full(len(A),10**8,dtype=int)
    np.minimum.at(tight,inv,Q@p-offset)
    keep = d*A.max(axis=1)>tight
    A,B = A[keep],tight[keep]
    def key(j):
        a = A[:,j]
        pos = a>0
        return ((1000*B[pos]//a[pos]).min(),-pos.sum()) if pos.any() else (10**7,0)
    order = sorted(range(G.shape[1]),key=key)
    M = np.asarray(scales,dtype=int)
    rem = M*d
    X = np.zeros((len(M),G.shape[1]),dtype=int)
    R = M[:,None]*B
    for t,j in enumerate(order):
        rest = order[t+1:]
        amin = A[:,rest].min(axis=1) if rest else np.zeros(len(A),dtype=int)
        a = A[:,j]-amin
        rhs = R-rem[:,None]*amin
        lo = np.zeros_like(rem) if rest else rem.copy()
        hi = rem.copy()
        pos,neg,flat = a>0,a<0,a==0
        if pos.any():
            hi = np.minimum(hi,(rhs[:,pos]//a[pos]).min(axis=1))
        if neg.any():
            lo = np.maximum(lo,(-((-rhs[:,neg])//a[neg])).max(axis=1))
        if flat.any():
            hi[(rhs[:,flat]<0).any(axis=1)] = -1
        length = np.maximum(0,hi-lo+1)
        ix = np.repeat(np.arange(len(M)),length)
        x = lo[ix]+np.arange(len(ix))-(length.cumsum()-length)[ix]
        M,X,rem = M[ix],X[ix],rem[ix]-x
        X[:,j] = x
        R = R[ix]-x[:,None]*A[:,j]
    assert (rem==0).all() and (R>=0).all()
    rhs = M[:,None]*(K@p)-X@G.T
    assert (rhs[:,groups[0]]>=0).all()
    ways = np.ones(len(M),dtype=np.int64)
    for i in range(1,len(groups),2):
        length = 1+rhs[:,groups[i]].min(axis=1)+rhs[:,groups[i+1]].min(axis=1)
        assert (length>=1).all()
        ways *= length
    ans = np.zeros(max(scales)+1,dtype=np.int64)
    np.add.at(ans,M,ways)
    return ans[np.asarray(scales)]

def triple(p):
    s,l,m = np.split(p,3)
    l,m = [np.r_[a[::-1].cumsum()[::-1],0] for a in (l,m)]
    return [l.tolist(),m.tolist(),(l+m-np.diff(np.r_[0,s,0])).tolist()]

start = time.monotonic()
for d in (1,2):
    for n,k in ((6,3),(5,2)):
        triples,normals = horn_data(n,k)
        rng = np.random.default_rng(2026120400+10*n+d)
        P = boundary_sample(n,k,d,normals,rng)
        engine = model(n,k,d)
        tested = len(P)
        P = P[small_counts(engine,P,d,1)==3]
        f2 = small_counts(engine,P,2*d,2)
        D = math.comb(n-1,2)
        M = np.arange(D+1)
        hist, examples = Counter(), {}
        for i,p in enumerate(P):
            slack = normals@p
            h = int(slack.argmin())
            q = int(slack[h])
            assert 0<=q<=2
            F = curve(engine,d,p,M)
            assert F[:3].tolist()==[1,3,int(f2[i])]
            coeff = [int(np.diff(F,n=j)[0]) for j in M]
            while len(coeff)>1 and coeff[-1]==0:
                coeff.pop()
            label = {(1,2):"linear",(1,2,1):"triangular"}.get(tuple(coeff))
            if label is None:
                for m in range(2,2*D+4):
                    v = sum(c*math.comb(m,j) for j,c in enumerate(coeff) if j<=m)
                    if v not in (2*m+1,math.comb(m+2,2)):
                        actual = int(curve(engine,d,p,[m])[0])
                        assert actual==v
                        print("CANDIDATE",triple(p),"cuts",p[:n-1].tolist(),"Horn",triples[h],
                              "slack",q,"M",m,"F(1),F(M)",3,actual,"Newton",coeff,flush=True)
                        raise SystemExit
                raise AssertionError(("unexpected interpolation",triple(p),F))
            hist[q,label] += 1
            size = max(p[:n-1])
            if (q,label) not in examples or examples[q,label][0] < size:
                examples[q,label] = (size,triple(p),p[:n-1].tolist(),triples[h],F.tolist())
        print("TARGETED",n,k,d,"mixed inequalities",len(normals),"distinct tested",tested,
              "F1=3",len(P),"by (minimum mixed slack,law)",dict(sorted(hist.items())),
              "seconds",round(time.monotonic()-start,1),flush=True)
        for typ in sorted(examples):
            if typ[0]==0 or (n==6 and typ[0]==1):
                print(" example",typ,"max cut, triple, cuts, zero-based Horn, F:",examples[typ],flush=True)
```
