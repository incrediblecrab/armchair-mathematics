```python
from collections import Counter
import numpy as np
import sympy as sp

# PGL(2,p)/S4 can be primitive even when PSL(2,p)/A4 on the same
# points is imprimitive. In particular the p=19,29 cases were not
# covered by screening maximal A4 subgroups of the simple socle.
def search(p):
    iv = np.array([0] + [pow(i, -1, p) for i in range(1, p)])
    def norm(g):
        g = np.asarray(g, dtype=np.int64) % p
        a = np.where(g[..., 0] != 0, g[..., 0], g[..., 1])
        assert np.all(a)
        return g * iv[a][..., None] % p
    def mm(g, h):
        a,b,c,d = np.moveaxis(g, -1, 0)
        e,f,s,t = np.moveaxis(h, -1, 0)
        return norm(np.stack((a*e+b*s, a*f+b*t, c*e+d*s, c*f+d*t), axis=-1))
    def inverse(g):
        a,b,c,d = np.moveaxis(g, -1, 0)
        return norm(np.stack((d,-b,-c,a), axis=-1))
    def key(g):
        a,b,c,d = np.moveaxis(g, -1, 0)
        return ((a*p+b)*p+c)*p+d
    def det(g):
        a,b,c,d = np.moveaxis(g, -1, 0)
        return (a*d-b*c) % p

    b,c,d = np.indices((p,p,p)).reshape(3,-1)
    c0,d0 = np.indices((p,p)).reshape(2,-1)
    E = np.vstack((np.stack((np.ones_like(b),b,c,d),axis=1),
                   np.stack((np.zeros_like(c0),np.ones_like(c0),c0,d0),axis=1)))
    E = E[det(E) != 0]
    I = np.array([1,0,0,1])
    assert np.array_equal(E[0],I) and len(E)==p*(p*p-1)
    lookup = np.full(p**4,-1,dtype=np.int32)
    lookup[key(E)] = np.arange(len(E))

    # A (2,3,4) generating pair has a transposition outside PSL and a
    # 3-cycle in PSL. All outside involutions are PGL-conjugate: their
    # trace is zero and their determinants have the same square class.
    nonsq = {a for a in range(1,p) if pow(a,(p-1)//2,p)==p-1}
    t = next(a for a in range(1,p) if (-a)%p in nonsq)
    X = norm([0,t,1,0])
    Z = E[np.all(mm(E,X)==mm(X,E),axis=1)]
    a,b,c = np.indices((p,p,p)).reshape(3,-1)
    candidates = np.stack((a,b,c,1-a),axis=1)
    Y = norm(candidates[det(candidates)==1])
    prod = mm(X,Y)
    square = mm(prod,prod)
    Y = Y[np.any(square!=I,axis=1) & np.all(mm(square,square)==I,axis=1)]
    assert len(Y) and np.all(mm(mm(Y,Y),Y)==I)
    ykeys = set(map(int,key(Y)))
    seen,classes = set(),{}
    for y in Y:
        if int(key(y)) in seen:
            continue
        orb = set(map(int,key(mm(mm(Z,y),inverse(Z)))))
        assert orb <= ykeys and not orb & seen
        seen.update(orb)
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
        assert len(H)==24 and sum(int(z) in nonsq for z in det(H))==12
        conj = mm(mm(Z[:,None,:],H[None,:,:]),inverse(Z)[:,None,:])
        canonical = min(tuple(row) for row in np.sort(key(conj),axis=1))
        classes.setdefault(canonical,(y,H))
    assert seen == ykeys
    print("p,order-3 partners,centralizer classes of S4 containing fixed X:",
          p,len(Y),len(classes),flush=True)

    def bfs(rows):
        L = []
        seen = front = 1
        while front:
            L.append(front)
            reach = 0
            for j in bits(front):
                reach |= rows[j]
            front = reach & ~seen
            seen |= front
        return L, seen == (1 << len(rows))-1
    def bits(mask):
        while mask:
            z = mask & -mask
            yield z.bit_length()-1
            mask ^= z
    def check(M,L):
        layers = [list(bits(z)) for z in L]
        b,c = [],[]
        for i,v in enumerate(layers):
            for j,out in ((i-1,c),(i+1,b)):
                if 0 <= j < len(layers):
                    vals = M[np.ix_(v,layers[j])].sum(axis=1)
                    if np.any(vals != vals[0]):
                        return None,i
                    out.append(int(vals[0]))
        return (tuple(b),tuple(c)),None

    for y,H in classes.values():
        cos = np.full(len(E),-1,dtype=np.int32)
        reps = []
        for j,g in enumerate(E):
            if cos[j]<0:
                members = lookup[key(mm(g,H))]
                assert np.all(members>=0) and np.all(cos[members]<0)
                cos[members] = len(reps)
                reps.append(j)
        V = E[reps]
        n = len(V)
        assert n*24==len(E)
        color = np.full(n,-1,dtype=np.int32)
        seeds,sizes = [],[]
        for j,g in enumerate(V):
            if color[j]<0:
                orb = np.unique(cos[lookup[key(mm(H,g))]])
                assert np.all(color[orb]<0)
                color[orb] = len(seeds)
                seeds.append(j)
                sizes.append(len(orb))
        r = len(seeds)
        sizes = np.array(sizes)
        Q = np.empty((r,r,r),dtype=np.int16)
        for h,j in enumerate(seeds):
            dest = cos[lookup[key(mm(V[j],V))]]
            assert dest[0]==j and np.unique(dest).size==n
            Q[:,h,:] = np.bincount(color*r+color[dest],minlength=r*r).reshape(r,r)
        assert np.all(Q.sum(axis=2)==sizes[:,None])
        assert np.all((Q[:,:,0]>0).sum(axis=1)==1)
        rev = Q[:,:,0].argmax(axis=1)
        assert np.array_equal(rev[rev],np.arange(r))

        single,multi,fail = Counter(),Counter(),Counter()
        live,dr = [],[]
        def record(M,L,names):
            arr,i = check(M,L)
            if arr is None:
                fail[i] += 1
            else:
                dr.append((names,arr))
        for j in range(1,r):
            t = int(rev[j])
            if t<j:
                continue
            M = Q[j] if j==t else Q[j]+Q[t]
            assert np.array_equal(sizes[:,None]*M,(sizes[:,None]*M).T)
            rows = [int.from_bytes(v.tobytes(),"little") for v in
                    np.packbits(M!=0,axis=1,bitorder="little")]
            L,connected = bfs(rows)
            assert connected, ("imprimitive",p,n,j)
            d = len(L)-1
            single[d] += 1
            if d>=5:
                rel = tuple(sorted({j,t}))
                live.append((rel,rows,M))
                record(M,L,(rel,))
        def extend(start,rows,M,names):
            for z in range(start,len(live)):
                rel,extra,add = live[z]
                both = [a|b for a,b in zip(rows,extra)]
                L,connected = bfs(both)
                assert connected
                d = len(L)-1
                multi[d] += 1
                if d>=5:
                    mat = M+add
                    record(mat,L,names+(rel,))
                    extend(z+1,both,mat,names+(rel,))
        for z,(rel,rows,M) in enumerate(live):
            extend(z+1,rows,M,(rel,))
        print("PGL/S4 p,degree,rank",p,n,r,
              "single diam",dict(sorted(single.items())),
              "visited multi diam",dict(sorted(multi.items())),
              "first nonuniform shell",dict(sorted(fail.items())),
              "DR",len(dr),flush=True)
        for names,arr in dr:
            print("  X,y",X.tolist(),y.tolist(),"left coset reps",
                  [[V[seeds[j]].tolist() for j in rel] for rel in names],
                  "array",arr,"certificate",certificate(arr),flush=True)
        yield Counter(actions=1,singles=sum(single.values()),multi=sum(multi.values()),
                      covered=(1<<sum(single.values()))-1,
                      d_ge5=len(dr)+sum(fail.values()),DR=len(dr))

def certificate(arr):
    b,c = arr
    d,k = len(b),b[0]
    b,c = (*b,0),(0,*c)
    a = [k-i-j for i,j in zip(b,c)]
    x = sp.Symbol("x")
    X = sp.Poly(x,x,domain=sp.QQ)
    one = X**0
    prev,P = one,X-a[0]
    for j in range(1,d+1):
        prev,P = P,(X-a[j])*P-b[j-1]*c[j]*prev
    iso = P.intervals(eps=sp.Rational(1,10000))
    assert len(iso)==d+1 and P.eval(k)==0 and iso[-1][0][0]<=k<=iso[-1][0][1]
    lo,hi = iso[-2][0]
    u = [one,X.mul_ground(sp.Rational(1,k))]
    for j in range(1,d):
        u.append(((X-a[j])*u[j]-c[j]*u[j-1]).mul_ground(sp.Rational(1,b[j])))
    def sign(t):
        if lo==hi:
            return int(sp.sign(t.eval(lo)))
        if t.is_zero or P.gcd(t).count_roots(lo,hi):
            return 0
        l,h = lo,hi
        while t.count_roots(l,h):
            l,h = P.refine_root(l,h,steps=4)
        return int(sp.sign(t.eval((l+h)/2)))
    tests = []
    for i in range(d//2+1,d-1):
        polys = [i*i*(one-u[e])-e*e*(one-u[i]) for e in (d-1,d)]
        signs = tuple(map(sign,polys))
        tests.append((i,signs))
        if signs==(1,1):
            print("STRICT WIN cross products",[t.as_expr() for t in polys],flush=True)
    scores = [sp.cancel(i*i*(1-u[1].as_expr())/(1-u[i].as_expr()))
              for i in range(d//2+1,d+1)]
    return sp.factor(P.as_expr()),(lo,hi),scores,tests

total = Counter()
for p in map(int,sp.primerange(5,50)):
    if p%8 in (3,5) and 257 <= p*(p*p-1)//24 <= 4095:
        for stats in search(p):
            total.update(stats)
print("PGL exceptional batch totals",dict(total),flush=True)
```
