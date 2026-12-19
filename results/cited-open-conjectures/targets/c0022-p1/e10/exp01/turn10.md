```python
from collections import Counter
from itertools import product
from math import gcd
import numpy as np
import sympy as sp

# PSU(3,q): nonisotropic points, self-polar triangles, real subplanes,
# and normalizers of irreducible cyclic tori.
def unitary(q):
    (p,f), = sp.factorint(q).items()
    e,S = 2*f,q*q
    digits = (np.arange(S)[:,None] // p**np.arange(e)) % p
    x = sp.Symbol("x")
    mod = next(z for z in digits if z[0] and
               sp.Poly.from_list([1,*map(int,z[::-1])],x,modulus=p).is_irreducible)
    wt = p**np.arange(e)
    add = (((digits[:,None]+digits[None,:]) % p) @ wt).astype(np.uint8)
    conv = np.zeros((2*e-1,S,S),dtype=np.int32)
    for i,j in product(range(e),repeat=2):
        conv[i+j] += digits[:,i,None]*digits[:,j]
    for i in range(2*e-2,e-1,-1):
        for j in range(e):
            conv[i-e+j] -= (conv[i] % p)*mod[j]
    mul = np.einsum("i,ijk->jk",wt,conv[:e] % p).astype(np.uint8)
    neg = (add==0).argmax(axis=1)
    inv = (mul==1).argmax(axis=1)
    def power(a,b):
        ans = np.ones_like(a)
        while b:
            if b&1:
                ans = mul[a,ans]
            a = mul[a,a]
            b //= 2
        return ans
    bar = power(np.arange(S),q)
    def mm(A,B):
        terms = [mul[A[..., :,j,None],B[...,None,j,:]] for j in range(3)]
        return add[add[terms[0],terms[1]],terms[2]]
    def adj(A):
        return bar[np.swapaxes(A[...,::-1,::-1],-1,-2)]
    def key(A):
        A = A.reshape(-1,9)
        z = A[np.arange(len(A)),(A!=0).argmax(axis=1)]
        return mul[A,inv[z,None]]
    I = np.eye(3,dtype=np.uint8)
    G = []
    def U(a,b):
        g = I.copy()
        g[0,1],g[1,2],g[0,2] = neg[bar[a]],a,b
        return g
    trace = add[np.arange(S),bar]
    for j in range(e):
        a = p**j
        b = np.flatnonzero(trace == neg[mul[a,bar[a]]])[0]
        G.append(U(a,b))
    for b in np.flatnonzero(trace==0)[1:]:
        G.append(U(0,b))
    t = next(i for i in range(1,S) if all(power(i,(S-1)//l)!=1 for l in sp.factorint(S-1)))
    G.append(np.diag(np.uint8([t,power(t,q-1),inv[bar[t]]])))
    g = I[::-1].copy()
    g[1,1] = neg[1]
    G.append(g)
    assert all(np.array_equal(mm(adj(g),g),I) for g in G)

    P = np.array([(1,a,b) for a,b in product(range(S),repeat=2)] +
                 [(0,1,b) for b in range(S)]+[(0,0,1)],dtype=np.uint8)
    def pack(P):
        a,b,c = P.T.astype(np.int32)
        return (a*S+b)*S+c
    lookup = np.full(S**3,-1,dtype=np.int32)
    lookup[pack(P)] = np.arange(len(P))
    def pointperm(g):
        W = mm(g,P.T).T
        z = W[np.arange(len(W)),(W!=0).argmax(axis=1)]
        idx = lookup[pack(mul[W,inv[z,None]])]
        assert np.all(idx>=0)
        return idx.astype(np.uint16)
    a,b,c = P.T
    norm = add[add[mul[bar[a],c],mul[bar[c],a]],mul[b,bar[b]]]
    iso = np.flatnonzero(norm==0)
    assert len(iso)==q**3+1
    loc = np.full(len(P),-1,dtype=np.int32)
    loc[iso] = np.arange(len(iso))
    def perm(g,singer):
        h = pointperm(g)
        return loc[h[iso]].astype(np.uint16) if singer else h
    h = gcd(3,q+1)
    N = q**3*(q**3+1)*(q*q-1)//h
    mid = S*S
    t = next(i for i in range(1,S) if trace[i])
    bases = [
        ("nonisotropic point",q*q*(q*q-q+1),[mid],0),
        ("self-polar triangle",N*h//(6*(q+1)**2),[mid,t,int(neg[bar[t]])],0),
        ("real subplane",N//(q*(q*q-1)),np.flatnonzero(np.all(bar[P]==P,axis=1)),0),
        ("Singer normalizer",N//(3*((q*q-q+1)//h)),None,(q*q-q+1)//h)]
    jobs = []
    for label,n,base,prime in bases:
        if not 257<=n<=4095:
            continue
        perms = [perm(g,prime) for g in G]
        if prime:
            assert sp.isprime(prime)
            ident = np.arange(len(iso),dtype=np.uint16)
            rng = np.random.default_rng(411)
            v = ident
            for _ in range(100000):
                v = perms[rng.integers(len(perms))][v]
                if not np.array_equal(v,ident):
                    w = ident
                    for j in range(prime):
                        w = v[w]
                    if np.array_equal(w,ident):
                        break
            else:
                raise RuntimeError("no torus generator")
            base = v
        else:
            base = np.sort(np.array(base,dtype=np.uint16))
        V,T,edges,pos = [],[I],[],{}
        def register(v):
            j = len(V)
            V.append(v)
            if prime:
                w = ident
                for _ in range(1,prime):
                    w = v[w]
                    assert w.tobytes() not in pos
                    pos[w.tobytes()] = j
            else:
                pos[v.tobytes()] = j
        def act(h,hi,v):
            return h[v[...,hi]] if prime else np.sort(h[v],axis=-1)
        register(base)
        inverses = [np.argsort(g) for g in perms]
        for i,v in enumerate(V):
            row = []
            for g,h,hi in zip(G,perms,inverses):
                w = act(h,hi,v)
                j = pos.get(w.tobytes())
                if j is None:
                    j = len(V)
                    assert j<n,(q,label,n)
                    register(w)
                    T.append(mm(g,T[i]))
                row.append(j)
            edges.append(row)
        assert len(V)==n,(q,label,len(V),n)
        V,T,edges = np.array(V),np.array(T),np.array(edges)
        def image(g):
            h = perm(g,prime)
            W = act(h,np.argsort(h),V)
            return np.fromiter((pos[w.tobytes()] for w in W),dtype=np.int32,count=n)

        # Select Schreier generators in the small matrix representation.
        # Count projective matrices exactly, identifying scalar multiples.
        def closure(gens):
            seen = {key(I)[0].tobytes()}
            front = I[None]
            while len(front):
                nxt = []
                for g in gens:
                    W = mm(g,front)
                    for w,k in zip(W,key(W)):
                        z = k.tobytes()
                        if z not in seen:
                            seen.add(z)
                            nxt.append(w)
                front = np.array(nxt)
            return seen
        H,known = [],closure([])
        for v in np.random.default_rng(703).permutation(n*len(G)):
            i,j = divmod(int(v),len(G))
            g = mm(adj(T[edges[i,j]]),mm(G[j],T[i]))
            if key(g)[0].tobytes() not in known:
                H.append(g)
                known = closure(H)
                if len(known)*n==N:
                    break
        assert len(known)*n==N,(q,label,len(known),n,N)
        hgens = [image(g) for g in H]
        color = np.full(n,-1,dtype=np.int32)
        seeds,sizes = [],[]
        for v in range(n):
            if color[v]>=0:
                continue
            j = len(seeds)
            seeds.append(v)
            queue = [v]
            color[v] = j
            for z in queue:
                for hgen in hgens:
                    w = hgen[z]
                    if color[w]<0:
                        color[w] = j
                        queue.append(w)
            sizes.append(len(queue))
        r = len(seeds)
        if r<6:
            print("PSU3",q,label,n,"rank",r,"excluded",flush=True)
            continue
        Q = np.empty((r,r,r),dtype=np.int32)
        for j,v in enumerate(seeds):
            dest = image(T[v])
            assert dest[0]==v and np.unique(dest).size==n
            Q[:,j,:] = np.bincount(r*color+color[dest],minlength=r*r).reshape(r,r)
        # Reconstruct a relation from the transporter matrix over the given
        # polynomial basis, even for the stabilizer of a cyclic group.
        jobs.append(((q,label,n,r),Q,np.array(sizes),T[seeds],V[0],tuple(mod)))
    return jobs

def shells(M):
    seen = np.zeros(len(M),dtype=bool)
    front = np.array([0])
    L = []
    while len(front):
        seen[front] = True
        L.append(front)
        front = np.flatnonzero(M[front].any(axis=0) & ~seen)
    return L,bool(seen.all())

def intersection(M,L):
    b,c = [],[]
    for i,lev in enumerate(L):
        for j,out in ((i-1,c),(i+1,b)):
            if 0<=j<len(L):
                v = M[np.ix_(lev,L[j])].sum(axis=1)
                if np.any(v!=v[0]):
                    return None,i
                out.append(int(v[0]))
    return (tuple(b),tuple(c)),None

def certificate(arr):
    b,c = arr
    d,k = len(b),b[0]
    b,c = (*b,0),(0,*c)
    a = [k-b[i]-c[i] for i in range(d+1)]
    x = sp.Symbol("x")
    X = sp.Poly(x,x,domain=sp.QQ)
    one = X**0
    prev,P = one,X-a[0]
    for j in range(1,d+1):
        prev,P = P,(X-a[j])*P-b[j-1]*c[j]*prev
    iso = P.intervals(eps=sp.Rational(1,10000))
    assert len(iso)==d+1 and iso[-1][0]==(k,k)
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
        z = [i*i*(one-u[e])-e*e*(one-u[i]) for e in (d-1,d)]
        tests.append((i,tuple(map(sign,z))))
        if tests[-1][1]==(1,1):
            print("STRICT WIN cross products",[t.as_expr() for t in z],flush=True)
    scores = [sp.cancel(i*i*(1-u[1].as_expr())/(1-u[i].as_expr()))
              for i in range(d//2+1,d+1)]
    return sp.factor(P.as_expr()),(lo,hi),scores,tests

def screen(label,Q,sizes,T,base,mod):
    r = len(Q)
    rev = Q[:,:,0].argmax(axis=1)
    assert np.all((Q[:,:,0]!=0).sum(axis=1)==1)
    assert np.array_equal(rev[rev],np.arange(r))
    live,good,fail = [],[],Counter()
    hist,multi = Counter(),Counter()
    def test(M,L,rels):
        arr,i = intersection(M,L)
        if arr:
            good.append((rels,arr))
        else:
            fail[i] += 1
    for j in range(1,r):
        t = int(rev[j])
        if t<j:
            continue
        M = Q[j] if j==t else Q[j]+Q[t]
        assert np.array_equal(sizes[:,None]*M,(sizes[:,None]*M).T)
        L,connected = shells(M)
        if not connected:
            print(label,"imprimitive, disconnected orbital",j,flush=True)
            return Counter(imprimitive=1)
        d = len(L)-1
        hist[d] += 1
        if d>=5:
            rel = tuple(sorted({j,t}))
            live.append((rel,M))
            test(M,L,(rel,))
    def extend(start,M,names):
        for z in range(start,len(live)):
            rel,add = live[z]
            both = M+add
            L,connected = shells(both)
            assert connected
            d = len(L)-1
            multi[d] += 1
            if d>=5:
                test(both,L,names+(rel,))
                extend(z+1,both,names+(rel,))
    for z,(rel,M) in enumerate(live):
        extend(z+1,M,(rel,))
    print(label,"single d",dict(sorted(hist.items())),"multi d visited",dict(sorted(multi.items())),
          "first nonuniform shell",dict(sorted(fail.items())),"DR",len(good),flush=True)
    for rels,arr in good:
        print("  field modulus coefficients below leading term",mod,"base",base.tolist(),
              "transporter matrices",tuple(tuple(T[j].tolist() for j in rel) for rel in rels),
              "array",arr,"P,theta interval,R,signs",certificate(arr),flush=True)
    return Counter(actions=1,singles=sum(hist.values()),multi_visited=sum(multi.values()),
                   unions_covered=(1<<sum(hist.values()))-1,d_ge5=sum(fail.values())+len(good),
                   DR=len(good))

tot = Counter()
for q in (3,4,5,7,8):
    for job in unitary(q):
        tot.update(screen(*job))
print("unitary batch totals",dict(tot),flush=True)
```
