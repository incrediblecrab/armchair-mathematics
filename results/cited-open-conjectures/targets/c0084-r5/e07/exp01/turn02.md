```python
import itertools
from collections import Counter
import numpy as np

def search(name, n, edges, D, screen=False):
    A = 2*np.eye(n, dtype=np.int64)
    for i,j in edges:
        A[i-1,j-1] = A[j-1,i-1] = -1
    D = tuple(i-1 for i in D)
    E = np.eye(n, dtype=np.int64)
    rho = np.ones(n, dtype=np.int64)

    def s(v,i):
        return v-v[...,i,None]*A[i]

    def sm(M,i):
        return M-A[i,:,None]*M[i]

    def maximize(v,H):
        ops = []
        while True:
            i = next((i for i in H if v[i]>0),None)
            if i is None:
                return v,ops
            v = s(v,i)
            ops.append(i)

    def word(v):
        w = []
        while np.any(v<0):
            i = int(np.flatnonzero(v<0)[0])
            w.append(i)
            v = s(v,i)
        assert np.array_equal(v,rho)
        return w

    def act(w,v):
        for i in reversed(w):
            v = s(v,i)
        return v

    def inverse(v):
        return act(word(v)[::-1],rho)

    def letters(w):
        return '.'.join(str(i+1) for i in w) or 'e'

    def root(a):
        if a.sum()<0:
            a = -a
        return ''.join(map(str,a.tolist()))

    seen = {a.tobytes() for a in E}
    roots = list(E.copy())
    for a in roots:
        for i,k in enumerate(A@a):
            if k:
                v = a.copy()
                v[i] -= k
                key = v.tobytes()
                if v[i]>=0 and key not in seen:
                    seen.add(key)
                    roots.append(v)
    R = np.asarray(sorted(roots,key=lambda a:tuple(a)))
    RA = R@A
    height = R.sum(axis=0)
    assert np.all(A@height==2)

    def reflect(v):
        return v-(R@v)[:,None]*RA

    def below(B,w):
        B = np.atleast_2d(B).copy()
        for i in w:
            ix = B[:,i]<0
            B[ix] = s(B[ix],i)
        return np.all(B==rho,axis=1)

    def degree(v,w):
        return int(below(reflect(v),w).sum())

    # Enumerate right cosets by the orbit of a dominant weight. Lift each
    # nontrivial simple step to the actual maximum, stored as a weight matrix.
    f = rho.copy()
    f[list(D)] = 0
    M0 = E
    _,ops = maximize(rho,D)
    for i in ops:
        M0 = sm(M0,i)
    orbit, matrices, parent = [f],[M0],[None]
    index = {f.tobytes():0}
    for c,v in enumerate(orbit):
        for i in np.flatnonzero(v>0):
            vv = s(v,i)
            key = vv.tobytes()
            if key not in index:
                index[key] = len(orbit)
                orbit.append(vv)
                matrices.append(sm(matrices[c],i))
                parent.append((c,i))
    F,M = np.asarray(orbit),np.asarray(matrices)
    U = M@rho
    lengths = (U@R.T<0).sum(axis=1)
    N = len(F)
    assert np.array_equal(M@f,F)
    def lookup(B):
        return np.fromiter((index[v.tobytes()] for v in B),np.int32,count=len(B))
    simple = np.array([lookup(s(F,i)) for i in range(n)])
    neigh = np.empty((N,len(R)),np.int32)
    for i,a in enumerate(R):
        neigh[:,i] = lookup(F-(F@a)[:,None]*RA[i])
    down = np.zeros((N,N),dtype=bool)
    down[0,0] = True
    for c,(v,i) in enumerate(parent[1:],1):
        assert lengths[c]==lengths[v]+1
        down[c] = down[v] | down[v,simple[i]]

    rs = {}
    for k in range(3):
        for r in itertools.product(D,repeat=k):
            m = E
            for i in reversed(r):
                m = sm(m,i)
            rs.setdefault((m@rho).tobytes(),(r,m))

    def direct(b,u,z,H,K,expected):
        W,X = inverse(u),inverse(b)
        Z = inverse(maximize(z,H)[0])
        ww = word(W)
        L = len(ww)
        assert below(X,word(Z))[0] and below(Z,ww)[0]
        assert degree(X,ww)==L and degree(Z,ww)>L
        allY = reflect(X)
        up = (allY@height<X@height) & below(allY,ww)
        eligible = []
        for j in np.flatnonzero(up):
            y = allY[j]
            if np.all(inverse(y)[list(K)]<0):
                eligible.append((root(R[j]),degree(y,ww)))
        assert sorted((a,d) for a,d in eligible if d>L)==sorted(expected)
        return dict(X=letters(word(X)),Z=letters(word(Z)),W=letters(ww),
                    K=letters(K),dX=L,dZ=degree(Z,ww),eligible=eligible)

    print('\nSTART',name,'roots',len(R),'cosets',N,'r choices',len(rs),flush=True)
    total = screened = 0
    stats = {(k,m):Counter() for k in range(3) for m in range(2)}
    losses = Counter()
    unmoved = Counter()
    replacements = Counter()
    distinct = {}
    best = None
    for top in range(N):
        ideal = down[top]
        L = int(lengths[top])
        deg = np.full(N,-1,dtype=np.int32)
        deg[ideal] = ideal[neigh[ideal]].sum(axis=1)
        assert deg[top]==L and np.all(deg[ideal]>=L)
        pos = np.flatnonzero(deg>L)
        if not len(pos):
            continue
        decisive = np.flatnonzero((deg==L) & down[pos].any(axis=0))
        total += len(decisive)
        H = tuple(np.flatnonzero(U[top]<0))
        for c in decisive:
            p = U[c]
            if screen and not np.all((p<0)|(U[top]<0)):
                continue
            screened += 1
            jpos = np.flatnonzero(deg[neigh[c]]>L)
            P,PA = R[jpos],RA[jpos]
            pd = deg[neigh[c,jpos]]
            origY = p-(P@p)[:,None]*PA
            old = (origY@height<p@height) & np.all(origY==U[neigh[c,jpos]],axis=1)
            assert old.any()
            zi = int(pos[np.flatnonzero(down[pos,c])[0]])
            for r,m in rs.values():
                g = M[c]@m
                pr = g@rho
                Ty = pr-(P@pr)[:,None]*PA
                for mode in range(2):
                    b,ops = maximize(pr,H) if mode else (pr,[])
                    Y = Ty
                    for i in ops:
                        Y = s(Y,i)
                    K = tuple(i for i in H if b[i]<0)
                    up = Y@height<b@height
                    live = up & np.all(Y[:,list(K)]<0,axis=1)
                    count = int(live.sum())
                    kept = int((old&live).sum())
                    stats[len(r),mode][count] += 1
                    losses[len(r),mode] += int(kept==0)
                    key = (top,b.tobytes())
                    assert distinct.setdefault(key,count)==count
                    if not r and not mode:
                        unmoved[int(old.sum()),count,kept] += 1
                        if not kept:
                            for j in np.flatnonzero(live):
                                replacements[letters(K),root(P[j]@g),int(pd[j]-L)] += 1
                    score = (int(kept>0),count,-int(up.sum()),-len(K),len(r),mode)
                    if best is None or score<best[0] or count==0:
                        expected = [(root(P[j]@g),int(pd[j])) for j in np.flatnonzero(live)]
                        details = dict(old_p=letters(word(p)),old_u=letters(word(U[top])),
                                       r=letters(r),h=letters(reversed(ops)),K=letters(K),
                                       old_positive_eligible=[root(a) for a in P[old]],
                                       survivors_old_root_new_root_degree=[
                                           (root(P[j]),root(P[j]@g),int(pd[j]))
                                           for j in np.flatnonzero(live)],
                                       positive_up=int(up.sum()))
                        best = (score,details,(b,U[top],U[zi],H,K,expected))
                        if count==0:
                            print('COUNTEREXAMPLE',name,details,direct(*best[2]),flush=True)
                            return True
    print('decisive before/after original screen',total,screened)
    print('bare inversion (old survivors,new survivors,old retained):',dict(sorted(unmoved.items())))
    print('replacement (whole K,new left root,defect), most frequent when all old labels lost:',
          replacements.most_common(5),'distinct triples',len(replacements))
    for k,v in stats.items():
        print('r length, maximize?',k,'survivor histogram',dict(sorted(v.items())),
              'all old survivors lost',losses[k])
    print('distinct (X,W)',len(distinct),'histogram',dict(sorted(Counter(distinct.values()).items())))
    if best:
        print('tightest old-label loss:',best[1])
        print('independent all-reflection/subword check:',direct(*best[2]))
    print('END',name,flush=True)
    return False

def run():
    eedges = [(1,3),(3,4),(2,4),(4,5),(5,6),(6,7),(7,8)]
    if search('E8/D7',8,eedges,range(2,9)):
        return
    # The supplied signed three-subset totals 48+80+124=252 across these ranks.
    for n in (9,8,10):
        edges = [(i,i+1) for i in range(1,n-1)]+[(n-2,n)]
        if search('D'+str(n)+'/omit-3',n,edges,[i for i in range(1,n+1) if i!=3]):
            return
    search('screened E6',6,eedges[:5],[1,3,4,6],screen=True)

run()
```
