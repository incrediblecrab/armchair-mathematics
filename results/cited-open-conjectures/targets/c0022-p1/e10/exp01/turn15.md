```python
from collections import Counter
from itertools import product
from math import gcd, prod
import numpy as np
import sympy as sp

# Symplectic socles: extension-field subgroups, orthogonal decompositions,
# complementary Lagrangians, and the Sp(4,2) subfield subgroup of Sp(4,4).
# Encode the objects by operators, avoiding permutation groups on a large
# ambient space. For example, an extension-field structure is represented
# by multiplication by alpha, modulo the conjugates of alpha over F_q.
def extension(add,mul,r):
    q = len(add)
    neg = (add==0).argmax(axis=1)
    digits = (np.arange(q**r)[:,None] // q**np.arange(r)) % q
    v = np.arange(q)
    for coeff in digits:
        if not coeff[0]:
            continue
        w = np.ones(q,dtype=int)
        for t in reversed(coeff):
            w = add[mul[w,v],t]
        if np.all(w):
            break
    else:
        raise ValueError("no irreducible polynomial")
    assert r in (2,3)  # root-free is sufficient here
    weights = q**np.arange(r)
    plus = (add[digits[:,None,:],digits[None,:,:]] @ weights).astype(np.uint8)
    conv = np.zeros((2*r-1,len(digits),len(digits)),dtype=np.uint8)
    for i,j in product(range(r),repeat=2):
        conv[i+j] = add[conv[i+j],mul[digits[:,i,None],digits[:,j]]]
    for i in range(2*r-2,r-1,-1):
        for j,c in enumerate(coeff):
            conv[i-r+j] = add[conv[i-r+j],neg[mul[c,conv[i]]]]
    times = (np.moveaxis(conv[:r],0,-1) @ weights).astype(np.uint8)
    return plus,times,digits,tuple(map(int,coeff))

def fpow(a,b,mul):
    ans = np.ones_like(a)
    while b:
        if b&1:
            ans = mul[ans,a]
        a = mul[a,a]
        b //= 2
    return ans

def certificate(arr):
    b,c = arr
    d,k = len(b),b[0]
    B,C = (*b,0),(0,*c)
    a = [k-i-j for i,j in zip(B,C)]
    x = sp.Symbol("x")
    X = sp.Poly(x,x,domain=sp.QQ)
    one = X**0
    prev,P = one,X-a[0]
    for j in range(1,d+1):
        prev,P = P,(X-a[j])*P-b[j-1]*C[j]*prev
    iso = P.intervals(eps=sp.Rational(1,10000))
    assert len(iso)==d+1 and P.eval(k)==0
    lo,hi = iso[-2][0]
    u = [one,X.mul_ground(sp.Rational(1,k))]
    for j in range(1,d):
        u.append(((X-a[j])*u[j]-C[j]*u[j-1]).mul_ground(sp.Rational(1,b[j])))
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
        pol = [i*i*(one-u[e])-e*e*(one-u[i]) for e in (d-1,d)]
        tests.append((i,tuple(map(sign,pol))))
        if tests[-1][1]==(1,1):
            print("STRICT WIN cross products",[t.as_expr() for t in pol],flush=True)
    scores = [sp.cancel(i*i*(1-u[1].as_expr())/(1-u[i].as_expr()))
              for i in range(d//2+1,d+1)]
    if lo==hi:
        scores = [z.subs(x,lo) for z in scores]
    return sp.factor(P.as_expr()),(lo,hi),scores,tests

def screen(Q,sizes):
    r = len(Q)
    assert np.all(Q.sum(axis=2)==sizes[:,None])
    assert np.all((Q[:,:,0]!=0).sum(axis=1)==1)
    rev = Q[:,:,0].argmax(axis=1)
    assert np.array_equal(rev[rev],np.arange(r))
    def shells(M):
        front = np.array([0])
        seen = np.zeros(r,dtype=bool)
        L = []
        while len(front):
            seen[front] = True
            L.append(front)
            front = np.flatnonzero(M[front].any(axis=0) & ~seen)
        return L,seen.all()
    def array(M,L):
        B,C = [],[]
        for i,row in enumerate(L):
            for j,out in ((i-1,C),(i+1,B)):
                if 0<=j<len(L):
                    v = M[np.ix_(row,L[j])].sum(axis=1)
                    if np.any(v!=v[0]):
                        return None,i
                    out.append(int(v[0]))
        return (tuple(B),tuple(C)),None
    hist,multi,fail = Counter(),Counter(),Counter()
    live,good = [],[]
    def visit(M,L,names):
        arr,i = array(M,L)
        if arr:
            good.append((names,arr))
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
            print("  imprimitive: disconnected symmetrized orbital",j,flush=True)
            return Counter(imprimitive=1),[]
        d = len(L)-1
        hist[d] += 1
        if d>=5:
            rel = tuple(sorted({j,t}))
            live.append((rel,M))
            visit(M,L,(rel,))
    def extend(start,M,names):
        for z in range(start,len(live)):
            rel,add = live[z]
            both = M+add
            L,connected = shells(both)
            assert connected
            d = len(L)-1
            multi[d] += 1
            if d>=5:
                visit(both,L,names+(rel,))
                extend(z+1,both,names+(rel,))
    for z,(rel,M) in enumerate(live):
        extend(z+1,M,(rel,))
    print("  single diam",dict(sorted(hist.items())),"visited multi diam",dict(sorted(multi.items())),
          "first nonuniform shell",dict(sorted(fail.items())),"DR",len(good),flush=True)
    return Counter(actions=1,singles=sum(hist.values()),multi=sum(multi.values()),
                   covered=(1<<sum(hist.values()))-1,
                   d_ge5=len(good)+sum(fail.values()),DR=len(good)),good

def test(r,q):
    (p,f), = sp.factorint(q).items()
    p,f = int(p),int(f)
    v = np.arange(p)
    add = ((v[:,None]+v)%p).astype(np.uint8)
    mul = ((v[:,None]*v)%p).astype(np.uint8)
    base_mod = None
    if f>1:
        add,mul,_,base_mod = extension(add,mul,f)
    neg = (add==0).argmax(axis=1).astype(np.uint8)
    inv = (mul==1).argmax(axis=1)
    primebasis = [p**j for j in range(f)]
    s = 2*r
    I = np.eye(s,dtype=np.uint8)
    J = I[np.r_[r:s,0:r]].copy()
    J[r:] = neg[J[r:]]
    def mm(A,B):
        out = mul[A[...,:,0,None],B[...,None,0,:]]
        for j in range(1,s):
            out = add[out,mul[A[...,:,j,None],B[...,None,j,:]]]
        return out
    def adj(A):
        return mm(mm(neg[J],np.swapaxes(A,-1,-2)),J)
    def tau(v,c):
        row = np.r_[neg[v[r:]],v[:r]]
        return add[I,mul[c,mul[v[:,None],row[None,:]]]]
    def spgens(basis):
        return [tau(z,a) for z in [*I,*[add[I[0],I[i]] for i in range(1,r)]]
                for a in basis]
    G = spgens(primebasis)
    def grouporder(r,q):
        return q**(r*r)*prod(q**(2*i)-1 for i in range(1,r+1))
    N = grouporder(r,q)
    jobs = []
    def job(name,h,rep,H,twist=None,mod=None):
        n,rem = divmod(N,h)
        assert not rem
        if 257<=n<=4095:
            jobs.append((name,n,np.asarray(rep,dtype=np.uint8),H,
                         np.arange(q) if twist is None else twist,mod))

    # Nondegenerate plane and its orthogonal complement.
    P = np.zeros_like(I)
    P[0,0] = P[r,r] = 1
    H = [tau(z,a) for z in I for a in primebasis]
    H += [tau(add[I[1],I[i]],a) for i in range(2,r) for a in primebasis]
    if r==2:
        H.append(I[[1,0,3,2]])
    both = [P,add[I,neg[P]]] if r==2 else [P]
    job("orthogonal decomposition",grouporder(1,q)*grouporder(r-1,q)*(2 if r==2 else 1),
        both,H)

    if r==2:
        P = np.diag([1,1,0,0]).astype(np.uint8)
        H = [J]
        for i,j in ((0,1),(1,0)):
            for a in primebasis:
                g = I.copy()
                g[i,j],g[r+j,r+i] = a,neg[a]
                H.append(g)
        prim = next(a for a in range(1,q)
                    if all(fpow(a,(q-1)//l,mul)!=1 for l in sp.factorint(q-1)))
        g = I.copy()
        g[0,0],g[r,r] = prim,inv[prim]
        H.append(g)
        job("complementary Lagrangians",2*(q*q-1)*(q*q-q),[P,add[I,neg[P]]],H)
    if r==2 and q==4:
        job("subfield Sp(4,2)",grouporder(2,2),[I],spgens([1]),mul.diagonal())

    # Identify the symplectic space with K^2, K=F_(q^r), using the trace
    # symplectic form. The x basis and y basis are trace-dual.
    T,U,digits,mod = extension(add,mul,r)
    K = q**r
    frob = fpow(np.arange(K),q,U)
    tr = np.arange(K,dtype=np.uint8)
    w = tr
    for _ in range(1,r):
        w = frob[w]
        tr = T[tr,w]
    assert np.all(tr<q)
    basis = q**np.arange(r)
    cy = tr[U[np.arange(K)[:,None],basis]]
    labels = cy @ basis
    assert np.unique(labels).size==K
    dual = np.argsort(labels)[basis]
    xx,yy = np.r_[basis,np.zeros(r,dtype=int)],np.r_[np.zeros(r,dtype=int),dual]
    def lin(fun):
        x,y = fun(xx,yy)
        return np.vstack((digits[x].T,cy[y].T)).astype(np.uint8)
    alpha = q
    obj = []
    for _ in range(r):
        obj.append(lin(lambda x,y:(U[alpha,x],U[alpha,y])))
        alpha = frob[alpha]
    assert len({z.tobytes() for z in obj})==r
    H = [lin(lambda x,y:(frob[x],frob[y]))]
    for b in basis:
        for a in primebasis:
            t = U[a,b]
            H.extend([lin(lambda x,y:(T[x,U[t,y]],y)),
                      lin(lambda x,y:(x,T[y,U[t,x]]))])
    job("extension-field SL2 normalizer",r*K*(K*K-1),obj,H,mod=mod)

    stats = Counter()
    for name,n,base,H,twist,mod in jobs:
        assert all(np.array_equal(mm(adj(g),g),I) for g in G+H)
        def act(g,V):
            return mm(mm(g,V),twist[adj(g)]).astype(np.uint8)
        V,Trep = [base],[I]
        index = {z.tobytes():0 for z in base}
        lo,hi = 0,1
        while lo<hi:
            Z,R = np.array(V[lo:hi]),np.array(Trep[lo:hi])
            for g in G:
                for w,t in zip(act(g,Z),mm(g,R)):
                    if w[0].tobytes() in index:
                        continue
                    j = len(V)
                    assert j<n,(q,r,name,"excess degree")
                    for z in w:
                        key = z.tobytes()
                        assert key not in index
                        index[key] = j
                    V.append(w)
                    Trep.append(t)
            lo,hi = hi,len(V)
        assert len(V)==n,(q,r,name,len(V),n)
        V = np.array(V)[:,0]
        def image(g):
            return np.fromiter((index[v.tobytes()] for v in act(g,V)),dtype=np.int32,count=n)
        hs = [image(g) for g in H]
        assert all(z[0]==0 for z in hs)
        color = np.full(n,-1,dtype=np.int32)
        seeds,sizes = [],[]
        for i in range(n):
            if color[i]>=0:
                continue
            j = len(seeds)
            seeds.append(i)
            queue = [i]
            color[i] = j
            for v in queue:
                for z in hs:
                    w = z[v]
                    if color[w]<0:
                        color[w] = j
                        queue.append(w)
            sizes.append(len(queue))
        rank = len(seeds)
        print("PSp",s,q,name,"degree,rank",n,rank,flush=True)
        if rank<6:
            stats["rank<6"] += 1
            continue
        Q = np.empty((rank,rank,rank),dtype=np.int16)
        for j,i in enumerate(seeds):
            dest = image(Trep[i])
            assert dest[0]==i and np.unique(dest).size==n
            Q[:,j,:] = np.bincount(rank*color+color[dest],minlength=rank**2).reshape(rank,rank)
        more,good = screen(Q,np.array(sizes))
        stats.update(more)
        for names,arr in good:
            print("  field polynomials below leading term",base_mod,mod,
                  "base operators",base.tolist(),"orbital transporters",
                  [[Trep[seeds[j]].tolist() for j in rel] for rel in names],
                  "array",arr,"P,theta interval,R,signs",certificate(arr),flush=True)
    return stats

total = Counter()
for r,q in [(3,2)]+[(2,q) for q in (3,4,5,7,8,9)]:
    total.update(test(r,q))
print("symplectic batch totals",dict(total),flush=True)
```
