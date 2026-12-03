```python
from collections import Counter
import numpy as np
import sympy as sp

# Complete the exceptional maximal-subgroup cases in Dickson's list for
# the simple socle PSL(2,q). The nonprime A5 case in range is q=7^2.
# Also check, rather than assume, that multiple PSL conjugacy classes of
# exceptional subgroups in the earlier prime-field searches are PGL-conjugate.
def exceptional(q,p,m,do_screen):
    v = np.arange(q,dtype=np.int32)
    a,b = v%p,v//p
    d = next(k for k in range(2,p) if pow(k,(p-1)//2,p)==p-1)
    add = (a[:,None]+a)%p + p*((b[:,None]+b)%p)
    mul = (a[:,None]*a+d*b[:,None]*b)%p + p*((a[:,None]*b+b[:,None]*a)%p)
    neg = (add==0).argmax(axis=1)
    inv = (mul==1).argmax(axis=1)
    def norm(A):
        A = np.asarray(A,dtype=np.int32)
        z = np.where(A[...,0]!=0,A[...,0],A[...,1])
        assert np.all(z!=0)
        return mul[A,inv[z][...,None]]
    def mm(A,B):
        a,b,c,d = np.moveaxis(A,-1,0)
        h,i,j,k = np.moveaxis(B,-1,0)
        return norm(np.stack([add[mul[a,h],mul[b,j]],add[mul[a,i],mul[b,k]],
                              add[mul[c,h],mul[d,j]],add[mul[c,i],mul[d,k]]],axis=-1))
    def inverse(A):
        a,b,c,d = np.moveaxis(A,-1,0)
        return norm(np.stack([d,neg[b],neg[c],a],axis=-1))
    def key(A):
        a,b,c,d = np.moveaxis(A,-1,0)
        return ((a*q+b)*q+c)*q+d
    def det(A):
        a,b,c,d = np.moveaxis(A,-1,0)
        return add[mul[a,d],neg[mul[b,c]]]
    I = norm([1,0,0,1])
    X = norm([0,neg[1],1,0])
    def conj(g,h):
        return mm(mm(g,h),inverse(g))

    # SL lifts of order-three projectivities have a unique choice of sign
    # with trace 1. All involutions are PGL-conjugate to X in PSL.
    A,B,C = np.indices((q,q,q),dtype=np.int32).reshape(3,-1)
    D = add[1,neg[A]]
    Y = np.stack([A,B,C,D],axis=-1)
    Y = norm(Y[det(Y)==1])
    XY = mm(X,Y)
    good = np.ones(len(Y),dtype=bool)
    w = XY
    for j in range(1,m):
        good &= key(w)!=key(I)
        w = mm(w,XY)
    Y = Y[good & (key(w)==key(I))]
    assert len(Y)>0
    ykeys = set(map(int,key(Y)))
    # Projectively commuting with X means commuting or anticommuting in GL.
    pairs = [(1,i) for i in range(q)]+[(0,1)]
    Z = np.array([[u,neg[v],v,u] for u,v in pairs]+
                 [[u,v,v,neg[u]] for u,v in pairs],dtype=np.int32)
    Z = norm(Z[det(Z)!=0])
    assert len(set(map(int,key(Z))))==len(Z)
    assert np.all(conj(Z,X)==X)

    hsize = {3:12,4:24,5:60}[m]
    def subgroup(y):
        H = [I]
        seen = {int(key(I))}
        for h in H:
            for g in (X,y):
                w = mm(h,g)
                k = int(key(w))
                if k not in seen:
                    H.append(w)
                    seen.add(k)
        assert len(H)==hsize
        return np.array(H)
    classes,done = {},set()
    pair_classes = 0
    for y in Y:
        if int(key(y)) in done:
            continue
        orb = set(map(int,key(conj(Z,y))))
        assert orb<=ykeys and not orb&done
        done.update(orb)
        pair_classes += 1
        H = subgroup(y)
        conjugates = conj(Z[:,None,:],H[None,:,:])
        can = min(tuple(sorted(map(int,row))) for row in key(conjugates))
        if can not in classes:
            classes[can] = (H,y)
    assert done==ykeys
    print("q,m,degree,valid y,centralizer orbits of y,subgroup classes fixing X:",
          q,m,q*(q*q-1)//(2*hsize),len(Y),pair_classes,len(classes),flush=True)
    if not do_screen:
        assert len(classes)==1
        return

    sq = np.unique(mul.diagonal()[1:])
    B,C,S = np.meshgrid(v,v,sq,indexing="ij")
    B,C,S = B.ravel(),C.ravel(),S.ravel()
    S2,D = np.meshgrid(sq,v,indexing="ij")
    S2,D = S2.ravel(),D.ravel()
    E = np.vstack((np.stack((np.ones_like(B),B,C,add[mul[B,C],S]),axis=1),
                   np.stack((np.zeros_like(D),np.ones_like(D),neg[S2],D),axis=1)))
    assert len(E)==q*(q*q-1)//2
    # Put the identity first so coset 0 is H.
    i, = np.flatnonzero(key(E)==key(I))
    E[[0,i]] = E[[i,0]]
    lookup = np.full(q**4,-1,dtype=np.int32)
    lookup[key(E)] = np.arange(len(E))
    def indices(A):
        out = lookup[key(A)]
        assert np.all(out>=0)
        return out
    for H,y in classes.values():
        cos = np.full(len(E),-1,dtype=np.int32)
        reps = []
        for j,g in enumerate(E):
            if cos[j]<0:
                row = indices(mm(g,H))
                assert np.all(cos[row]<0)
                cos[row] = len(reps)
                reps.append(j)
        V = E[reps]
        n = len(V)
        assert n*hsize==len(E)
        color = np.full(n,-1,dtype=np.int32)
        seeds,sizes = [],[]
        for j,g in enumerate(V):
            if color[j]<0:
                orb = np.unique(cos[indices(mm(H,g))])
                assert np.all(color[orb]<0)
                color[orb] = len(seeds)
                seeds.append(j)
                sizes.append(len(orb))
        r = len(seeds)
        Q = np.empty((r,r,r),dtype=np.int32)
        for h,j in enumerate(seeds):
            dest = cos[indices(mm(V[j],V))]
            assert dest[0]==j and np.unique(dest).size==n
            Q[:,h,:] = np.bincount(r*color+color[dest],minlength=r*r).reshape(r,r)
        rev = Q[:,:,0].argmax(axis=1)
        assert np.all((Q[:,:,0]!=0).sum(axis=1)==1)
        assert np.array_equal(rev[rev],np.arange(r))
        sizes = np.array(sizes)
        def layers(M):
            seen = np.zeros(r,dtype=bool)
            front = np.array([0])
            L = []
            while len(front):
                seen[front] = True
                L.append(front)
                front = np.flatnonzero(M[front].any(axis=0) & ~seen)
            assert seen.all()
            return L
        def array(M,L):
            B,C = [],[]
            for i,lev in enumerate(L):
                for j,out in ((i-1,C),(i+1,B)):
                    if 0<=j<len(L):
                        v = M[np.ix_(lev,L[j])].sum(axis=1)
                        if np.any(v!=v[0]):
                            return None,(i,j,int(v.min()),int(v.max()))
                        out.append(int(v[0]))
            return (tuple(B),tuple(C)),None
        live,dr = [],[]
        hist,multi,fail = Counter(),Counter(),Counter()
        def test(M,L,rels):
            arr,w = array(M,L)
            if arr:
                dr.append((rels,arr))
            else:
                fail[w]+=1
        for j in range(1,r):
            t = int(rev[j])
            if t<j:
                continue
            M = Q[j] if j==t else Q[j]+Q[t]
            assert np.array_equal(sizes[:,None]*M,(sizes[:,None]*M).T)
            L = layers(M)
            hist[len(L)-1]+=1
            if len(L)>=6:
                rel = tuple(sorted({j,t}))
                live.append((rel,M))
                test(M,L,(rel,))
        def extend(start,M,names):
            for z in range(start,len(live)):
                rel,extra = live[z]
                both = M+extra
                L = layers(both)
                multi[len(L)-1]+=1
                if len(L)>=6:
                    test(both,L,names+(rel,))
                    extend(z+1,both,names+(rel,))
        for z,(rel,M) in enumerate(live):
            extend(z+1,M,(rel,))
        print("PSL(2,49)/A5: degree,rank",n,r,"single d",dict(sorted(hist.items())),
              "multi visited",dict(sorted(multi.items())),"failure witnesses",dict(fail),
              "DR",len(dr),"nonempty unions covered",(1<<sum(hist.values()))-1,flush=True)
        for rels,arr in dr:
            b,c = arr
            B,C = (*b,0),(0,*c)
            D,k = len(b),b[0]
            a = [k-i-j for i,j in zip(B,C)]
            t = sp.Symbol("t")
            L = sp.diag(*a)
            for i in range(D):
                L[i,i+1],L[i+1,i] = b[i],c[i]
            P = sp.Poly(L.charpoly(t).as_expr(),t)
            roots = P.real_roots()
            assert len(roots)==D+1 and roots[-1]==k
            theta = roots[-2]
            u = [sp.S.One,theta/k]
            for i in range(1,D):
                u.append(sp.cancel(((theta-a[i])*u[i]-C[i]*u[i-1])/B[i]))
            R = {i:sp.cancel(i*i*(1-u[1])/(1-u[i])) for i in range(D//2+1,D+1)}
            signs = [(i,tuple(int(sp.sign(sp.polys.numberfields.to_number_field(
                         R[i]-R[e],theta).to_root())) for e in (D-1,D)))
                     for i in range(D//2+1,D-1)]
            print("  field z²=",d,"X,y",X.tolist(),y.tolist(),"coset reps",
                  [[V[seeds[j]].tolist() for j in rel] for rel in rels],
                  "array",arr,"P",P.as_expr(),"theta",theta,"R",R,"signs",signs,flush=True)

for p in map(int,sp.primerange(5,81)):
    for m,h,ok in ((3,12,p%8 in (3,5) and p%5 in (2,3)),
                   (4,24,p%8 in (1,7)),(5,60,p%5 in (1,4))):
        if ok and 257<=p*(p*p-1)//(2*h)<=4095:
            exceptional(p,p,m,False)
exceptional(49,7,5,True)
```
