```python
from collections import Counter
import numpy as np
import sympy as sp

# A primitive almost-simple group can have an imprimitive simple socle.
# Check the exceptional A4 and S4 stabilizers over F_25 and F_49 for
# every intermediate group between PSL(2,q) and PΓL(2,q), not just for
# the largest extension. Fusing only under the largest could miss a graph.
def search(p,m):
    q = p*p
    size = {3:12,4:24}[m]
    N = q*(q*q-1)//2
    assert 257 <= N//size <= 4095
    delta = next(a for a in range(2,p) if pow(a,(p-1)//2,p)==p-1)
    v = np.arange(q,dtype=np.int32)
    a,b = v%p,v//p
    add = (a[:,None]+a)%p + p*((b[:,None]+b)%p)
    mul = (a[:,None]*a+delta*b[:,None]*b)%p + p*((a[:,None]*b+b[:,None]*a)%p)
    neg = (add==0).argmax(axis=1)
    inv = (mul==1).argmax(axis=1)
    bar = a+p*((-b)%p)
    def norm(A):
        A = np.asarray(A,dtype=np.int32)
        z = np.where(A[...,0]!=0,A[...,0],A[...,1])
        assert np.all(z)
        return mul[A,inv[z][...,None]]
    def mm(A,B):
        a,b,c,d = np.moveaxis(A,-1,0)
        e,f,s,t = np.moveaxis(B,-1,0)
        return norm(np.stack((add[mul[a,e],mul[b,s]],add[mul[a,f],mul[b,t]],
                              add[mul[c,e],mul[d,s]],add[mul[c,f],mul[d,t]]),axis=-1))
    def inverse(A):
        a,b,c,d = np.moveaxis(A,-1,0)
        return norm(np.stack((d,neg[b],neg[c],a),axis=-1))
    def det(A):
        a,b,c,d = np.moveaxis(A,-1,0)
        return add[mul[a,d],neg[mul[b,c]]]
    def key(A):
        a,b,c,d = np.moveaxis(A,-1,0)
        return ((a*q+b)*q+c)*q+d
    def conj(A,B):
        return mm(mm(A,B),inverse(A))
    I = norm([1,0,0,1])
    X = norm([0,neg[1],1,0])

    b,c,d = np.indices((q,q,q),dtype=np.int32).reshape(3,-1)
    c0,d0 = np.indices((q,q),dtype=np.int32).reshape(2,-1)
    E = np.vstack((np.stack((np.ones_like(b),b,c,d),axis=1),
                   np.stack((np.zeros_like(c0),np.ones_like(c0),c0,d0),axis=1)))
    E = E[det(E)!=0]
    assert len(E)==2*N and np.array_equal(E[0],I)
    sq = np.unique(mul.diagonal()[1:])
    parity = (~np.isin(det(E),sq)).astype(np.int32)
    S = E[parity==0]
    lookup = np.full(q**4,-1,dtype=np.int32)
    lookup[key(S)] = np.arange(N)
    def ix(V):
        z = lookup[key(V)]
        assert np.all(z>=0)
        return z

    # As in the prime-field batch, classify all generating pairs up to
    # PGL-conjugacy with the involution fixed.
    a,b,c = np.indices((q,q,q),dtype=np.int32).reshape(3,-1)
    Y = np.stack((a,b,c,add[1,neg[a]]),axis=1)
    Y = norm(Y[det(Y)==1])
    XY = mm(X,Y)
    hit = np.ones(len(Y),dtype=bool)
    z = XY
    for _ in range(1,m):
        hit &= np.any(z!=I,axis=1)
        z = mm(z,XY)
    Y = Y[hit & np.all(z==I,axis=1)]
    Z = E[np.all(mm(E,X)==mm(X,E),axis=1)]
    seen,classes = set(),{}
    for y in Y:
        if int(key(y)) in seen:
            continue
        seen.update(map(int,key(conj(Z,y))))
        H = [I]
        keys = {int(key(I))}
        for h in H:
            for g in (X,y):
                w = mm(h,g)
                k = int(key(w))
                if k not in keys:
                    keys.add(k)
                    H.append(w)
        H = np.array(H)
        assert len(H)==size
        can = min(map(tuple,np.sort(key(conj(Z[:,None,:],H[None,:,:])),axis=1)))
        classes.setdefault(can,(y,H))
    assert seen==set(map(int,key(Y))) and classes
    print("q,triangle type,degree,PGL classes",q,m,N//size,len(classes),flush=True)

    for y,H in classes.values():
        keys = key(H)
        aut = {}
        # The outer group is C2 x C2, labelled by det parity + 2*frob.
        for f in (0,1):
            good = np.isin(key(conj(E,bar[X] if f else X)),keys)
            good &= np.isin(key(conj(E,bar[y] if f else y)),keys)
            for e in (0,1):
                ids = np.flatnonzero(good & (parity==e))
                if len(ids):
                    aut[e+2*f] = (E[ids[0]],f,len(ids))
        ns = aut[0][2]
        print("  |N_socle(H)|",ns,"available outer cosets",sorted(aut),flush=True)
        if ns>size:
            # H < N_S(H) < S is invariant under every candidate point stabilizer.
            print("  all extensions imprimitive by the socle normalizer",flush=True)
            continue
        assert ns==size and all(z[2]==size for z in aut.values())
        cos = np.full(N,-1,dtype=np.int32)
        reps = []
        for j,g in enumerate(S):
            if cos[j]<0:
                row = ix(mm(g,H))
                assert np.all(cos[row]<0)
                cos[row] = len(reps)
                reps.append(j)
        V = S[reps]
        n = len(V)
        assert n*size==N
        hgens = [cos[ix(mm(g,V))] for g in (X,y)]
        extras = {}
        for tag,(g,f,_) in aut.items():
            dest = cos[ix(conj(g,bar[V] if f else V))]
            assert dest[0]==0 and np.unique(dest).size==n
            extras[tag] = dest
        for tags in ((),(1,),(2,),(3,),(1,2)):
            if not all(t in aut for t in tags):
                continue
            gens = hgens+[extras[t] for t in tags]
            color = np.full(n,-1,dtype=np.int32)
            seeds,sizes = [],[]
            for j in range(n):
                if color[j]>=0:
                    continue
                h = len(seeds)
                seeds.append(j)
                color[j] = h
                queue = [j]
                for z in queue:
                    for g in gens:
                        w = g[z]
                        if color[w]<0:
                            color[w] = h
                            queue.append(w)
                sizes.append(len(queue))
            r = len(seeds)
            if r<6:
                print("  outer generators",tags,"rank",r,"excluded",flush=True)
                continue
            Q = np.empty((r,r,r),dtype=np.int16)
            for h,j in enumerate(seeds):
                dest = cos[ix(mm(V[j],V))]
                assert dest[0]==j and np.unique(dest).size==n
                Q[:,h,:] = np.bincount(r*color+color[dest],minlength=r*r).reshape(r,r)
            sizes = np.array(sizes)
            assert np.all(Q.sum(axis=2)==sizes[:,None])
            assert np.all((Q[:,:,0]>0).sum(axis=1)==1)
            rev = Q[:,:,0].argmax(axis=1)
            assert np.array_equal(rev[rev],np.arange(r))
            def layers(M):
                seen = np.zeros(r,dtype=bool)
                front = np.array([0])
                L = []
                while len(front):
                    L.append(front)
                    seen[front] = True
                    front = np.flatnonzero(M[front].any(axis=0) & ~seen)
                return L,seen.all()
            def array(M,L):
                b,c = [],[]
                for i,lev in enumerate(L):
                    for j,out in ((i-1,c),(i+1,b)):
                        if 0<=j<len(L):
                            v = M[np.ix_(lev,L[j])].sum(axis=1)
                            if np.any(v!=v[0]):
                                return None
                            out.append(int(v[0]))
                return tuple(b),tuple(c)
            hist,multi,good,live = Counter(),Counter(),[],[]
            for j in range(1,r):
                t = int(rev[j])
                if t<j:
                    continue
                M = Q[j] if j==t else Q[j]+Q[t]
                assert np.array_equal(sizes[:,None]*M,(sizes[:,None]*M).T)
                L,connected = layers(M)
                if not connected:
                    print("  outer generators",tags,"rank",r,"imprimitive, orbital",j,
                          "base component size",sum(int(sizes[v].sum()) for v in L),flush=True)
                    break
                d = len(L)-1
                hist[d]+=1
                if d>=5:
                    rel = tuple(sorted({j,t}))
                    live.append((rel,M))
                    arr = array(M,L)
                    if arr:
                        good.append(((rel,),arr))
            else:
                def extend(start,M,names):
                    for z in range(start,len(live)):
                        rel,add = live[z]
                        both = M+add
                        L,connected = layers(both)
                        assert connected
                        d = len(L)-1
                        multi[d]+=1
                        if d>=5:
                            arr = array(both,L)
                            if arr:
                                good.append((names+(rel,),arr))
                            extend(z+1,both,names+(rel,))
                for z,(rel,M) in enumerate(live):
                    extend(z+1,M,(rel,))
                print("  primitive outer generators",tags,"rank",r,
                      "single d",dict(sorted(hist.items())),"multi d",dict(sorted(multi.items())),
                      "DR",len(good),flush=True)
                for rels,arr in good:
                    b,c = arr
                    d,k = len(b),b[0]
                    B,C = (*b,0),(0,*c)
                    a = [k-i-j for i,j in zip(B,C)]
                    L = sp.diag(*a)
                    for i in range(d):
                        L[i,i+1],L[i+1,i] = b[i],c[i]
                    x = sp.Symbol("x")
                    P = L.charpoly(x).as_poly()
                    roots = P.intervals(eps=sp.Rational(1,10000))
                    assert len(roots)==d+1 and P.eval(k)==0
                    lo,hi = roots[-2][0]
                    u = [sp.S.One,x/k]
                    for i in range(1,d):
                        u.append(sp.expand(((x-a[i])*u[i]-C[i]*u[i-1])/B[i]))
                    def sign(expr):
                        t = sp.Poly(expr,x,domain=sp.QQ)
                        if lo==hi:
                            return int(sp.sign(t.eval(lo)))
                        if t.is_zero or P.gcd(t).count_roots(lo,hi):
                            return 0
                        l,h = lo,hi
                        while t.count_roots(l,h):
                            l,h = P.refine_root(l,h,steps=4)
                        return int(sp.sign(t.eval((l+h)/2)))
                    tests = [(i,tuple(sign(i*i*(1-u[e])-e*e*(1-u[i])) for e in (d-1,d)))
                             for i in range(d//2+1,d-1)]
                    print("    z², H generators,semilinear stabilizer extras",delta,
                          X.tolist(),y.tolist(),[(aut[t][0].tolist(),aut[t][1]) for t in tags],
                          "orbital reps",[[V[seeds[j]].tolist() for j in rel] for rel in rels],
                          "array",arr,"P,theta interval,u,signs",P.as_expr(),(lo,hi),u,tests,flush=True)

for p,m in ((5,3),(5,4),(7,4)):
    search(p,m)
```
