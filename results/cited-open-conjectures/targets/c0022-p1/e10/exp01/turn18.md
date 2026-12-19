```python
from collections import Counter, deque
from itertools import product
import numpy as np
import sympy as sp

# Catalogue-free exhaustive slice. For a maximal H of a nonabelian simple G,
# any minimal normal subgroup K of H has N_G(K)=H. In the groups below
# |H| <= |G|/257 <= 242. K is therefore elementary abelian, A5, or PSL(2,7).
# Only PSU(3,4) has cap >= 168, and 7 does not divide its order.
def field(p,e):
    q = p**e
    D = np.arange(q)[:,None]//p**np.arange(e)%p
    x = sp.Symbol("x")
    f = next(z for z in D if z[0] and
             sp.Poly.from_list([1,*map(int,z[::-1])],x,modulus=p).is_irreducible)
    wt = p**np.arange(e)
    add = (((D[:,None,:]+D[None,:,:])%p)@wt).astype(np.int32)
    conv = np.zeros((2*e-1,q,q),dtype=np.int32)
    for i,j in product(range(e),repeat=2):
        conv[i+j] += D[:,i,None]*D[:,j]
    for i in range(2*e-2,e-1,-1):
        for j,c in enumerate(f):
            conv[i-e+j] -= (conv[i]%p)*c
    mul = np.einsum("i,ijk->jk",wt,conv[:e]%p).astype(np.int32)
    return add,mul,(add==0).argmax(axis=1),(mul==1).argmax(axis=1)

def natural(kind,q):
    (p,e), = sp.factorint(q).items()
    unit = kind=="U"
    add,mul,neg,inv = field(p,e*(2 if unit else 1))
    Q = len(add)
    d = 4 if kind=="Sp" else 3
    I = np.eye(d,dtype=np.int32)
    P = np.array([a for a in product(range(Q),repeat=d)
                  if next((v for v in a if v),0)==1],dtype=np.int32)
    G = []
    if unit:
        bar = np.ones(Q,dtype=np.int32)
        for _ in range(q):
            bar = mul[bar,np.arange(Q)]
        trace = add[np.arange(Q),bar]
        a,b,c = P.T
        P = P[add[add[mul[bar[a],c],mul[a,bar[c]]],mul[b,bar[b]]]==0]
        for a in [0,*[p**j for j in range(2*e)]]:
            for b in np.flatnonzero(trace==neg[mul[a,bar[a]]]):
                u = I.copy()
                u[0,1],u[1,2],u[0,2] = neg[bar[a]],a,b
                G.append(u)
                if a:
                    break
        w = I[::-1].copy()
        w[1,1] = neg[1]
        G.append(w)
    elif kind=="Sp":
        for z in [*I,add[I[0],I[1]]]:
            row = np.r_[neg[z[2:]],z[:2]]
            G.append(add[I,mul[z[:,None],row]])
    else:
        for i in range(d):
            for j in range(e):
                u = I.copy()
                u[i,(i+1)%d] = p**j
                G.append(u)
    wt = Q**np.arange(d)
    loc = np.full(Q**d,-1)
    loc[P@wt] = np.arange(len(P))
    gens = []
    for g in G:
        Z = np.zeros_like(P)
        for j in range(d):
            Z = add[Z,mul[P[:,j,None],g[:,j]]]
        u = Z[np.arange(len(P)),(Z!=0).argmax(axis=1)]
        h = loc[mul[Z,inv[u,None]]@wt]
        assert np.array_equal(np.sort(h),np.arange(len(P)))
        if np.any(h!=np.arange(len(P))):
            gens.append(h.astype(np.uint8))
    return gens

def alternating(n):
    def cycle(seq):
        g = np.arange(n,dtype=np.uint8)
        g[seq] = seq[1:]+seq[:1]
        return g
    return [cycle(list(range(0 if n%2 else 1,n))),cycle([0,1,2])]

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
    tests = [(i,tuple(sign(i*i*(one-u[t])-t*t*(one-u[i])) for t in (d-1,d)))
             for i in range(d//2+1,d-1)]
    scores = [sp.cancel(i*i*(1-u[1].as_expr())/(1-u[i].as_expr()))
              for i in range(d//2+1,d+1)]
    return sp.factor(P.as_expr()),(lo,hi),[t.subs(x,lo) if lo==hi else t for t in scores],tests

def run(name,S,N):
    n0 = len(S[0])
    E = [np.arange(n0,dtype=np.uint8)]
    seen = {E[0].tobytes()}
    for v in E:
        for g in S:
            w = g[v]
            z = w.tobytes()
            if z not in seen:
                seen.add(z)
                E.append(w)
                assert len(E)<=N
    E = np.array(E)
    del seen
    assert len(E)==N,(name,len(E),N)
    # A small faithful tuple, used only for indexing permutation products.
    rem = E
    base = []
    while len(rem)>1:
        j = int(np.argmin((rem==E[0]).sum(axis=0)))
        base.append(j)
        rem = rem[rem[:,j]==j]
    weights = n0**np.arange(len(base),dtype=np.int64)
    keys = E[:,base]@weights
    sort = np.argsort(keys)
    sortedkeys = keys[sort]
    assert np.unique(keys).size==N
    def ix(t):
        code = t@weights
        i = np.searchsorted(sortedkeys,code)
        assert np.all(sortedkeys[i]==code)
        return sort[i].astype(np.int32)
    def left(t,A):
        return ix(E[t][E[A][:,base]])
    ri = np.argsort(E,axis=1)[:,base]
    def conjug(z,A=None):
        F,I = (E,ri) if A is None else (E[A],ri[A])
        return ix(np.take_along_axis(F,E[z][I],axis=1))
    steps = [ix(g[E[:,np.argsort(g)[base]]]) for g in S]
    order = np.zeros(N,dtype=np.int16)
    w = E.copy()
    j = 1
    while not np.all(order):
        order[(order==0)&np.all(w==E[0],axis=1)] = j
        w = np.take_along_axis(E,w,axis=1)
        j += 1
    def closure(gens,cap):
        hit = np.zeros(N,dtype=bool)
        front = np.array([0],dtype=np.int32)
        hit[0] = True
        count = 1
        while len(front):
            z = np.unique(np.concatenate([left(t,front) for t in gens]))
            front = z[~hit[z]]
            hit[front] = True
            count += len(front)
            if count>cap:
                return None
        return np.flatnonzero(hit).astype(np.int32)
    def register(A,seen):
        A = np.sort(np.asarray(A,dtype=np.int32))
        k = A.tobytes()
        if k in seen:
            return 0
        seen.add(k)
        queue = deque([A])
        count = 1
        while queue:
            v = queue.popleft()
            for g in steps:
                w = np.sort(g[v])
                k = w.tobytes()
                if k not in seen:
                    seen.add(k)
                    queue.append(w)
                    count += 1
        return count
    Kclasses,Hclasses = set(),set()
    queue,jobs = [],[]
    def add(A,gen,typ):
        length = register(A,Kclasses)
        if length:
            queue.append((A,gen,typ,length))
    cap = N//257
    assert cap<360 and (cap<168 or N%7)
    invol = []
    for p in map(int,sp.factorint(N)):
        if p>cap:
            continue
        marked = np.zeros(N,dtype=bool)
        for z in np.flatnonzero(order==p):
            if marked[z]:
                continue
            marked[conjug(z)] = True
            A = closure([z],p)
            assert len(A)==p
            add(A,[int(z)],p)
            if p==2:
                invol.append(int(z))
    if cap>=60 and N%60==0:
        ys = np.flatnonzero(order==3)
        for z in invol:
            C = np.flatnonzero(conjug(z)==z)
            marked = np.zeros(N,dtype=bool)
            for y in ys[order[left(z,ys)]==5]:
                if not marked[y]:
                    marked[conjug(y,C)] = True
                    A = closure([z,y],60)
                    assert A is not None and len(A)==60
                    add(A,[z,int(y)],"A5")
    for K,gen,typ,length in queue:
        inside = np.zeros(N,dtype=bool)
        inside[K] = True
        central = np.ones(N,dtype=bool)
        normal = central.copy()
        for z in gen:
            conj = conjug(z)
            normal &= inside[conj]
            central &= conj==z
        H = np.flatnonzero(normal).astype(np.int32)
        assert len(H)*length==N
        if 257<=length<=4095 and register(H,Hclasses):
            jobs.append((H,gen,typ))
        if isinstance(typ,int) and typ*len(K)<=cap:
            allowed = central & ~inside & (order==typ)
            for z in np.flatnonzero(allowed):
                if not allowed[z]:
                    continue
                cosets = [K]
                for _ in range(1,typ):
                    cosets.append(left(z,cosets[-1]))
                U = np.sort(np.concatenate(cosets))
                assert np.unique(U).size==len(U)
                allowed[U] = False
                add(U,[*gen,int(z)],typ)
    print(name,"minimal-normal candidates by type/order",
          dict(Counter((str(t),len(K)) for K,_,t,_ in queue)),
          "in-window normalizer classes",len(jobs),flush=True)

    tot = Counter()
    for H,gen,typ in jobs:
        cos = np.full(N,-1,dtype=np.int32)
        reps = []
        for v in range(N):
            if cos[v]<0:
                row = left(v,H)
                assert np.all(cos[row]<0)
                cos[row] = len(reps)
                reps.append(v)
        reps = np.array(reps)
        n = len(reps)
        assert n*len(H)==N
        F = E[H]
        color = np.full(n,-1,dtype=np.int32)
        seeds,sizes = [],[]
        for v,t in enumerate(reps):
            if color[v]<0:
                orb = np.unique(cos[ix(F[:,E[t,base]])])
                assert np.all(color[orb]<0)
                color[orb] = len(seeds)
                seeds.append(v)
                sizes.append(len(orb))
        r = len(seeds)
        if r<6:
            tot["low_rank"] += 1
            continue
        acts = [cos[ix(g[E[reps][:,base]])] for g in S]
        def universal(j):
            ds = list(range(n))
            def root(i):
                while ds[i]!=i:
                    ds[i] = ds[ds[i]]
                    i = ds[i]
                return i
            q0 = deque([(0,j)])
            count = n
            while q0:
                u,v = q0.popleft()
                a,b = root(u),root(v)
                if a!=b:
                    ds[a] = b
                    count -= 1
                    if count==1:
                        return True
                    q0.extend((int(g[u]),int(g[v])) for g in acts)
            return False
        if not all(universal(seeds[h]) for h in sorted(range(1,r),key=sizes.__getitem__)):
            tot["imprimitive_rank6+"] += 1
            continue
        Q = np.empty((r,r,r),dtype=np.int16)
        for h,v in enumerate(seeds):
            dest = cos[left(reps[v],reps)]
            assert dest[0]==v and np.unique(dest).size==n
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
                seen[front] = True
                L.append(front)
                front = np.flatnonzero(M[front].any(axis=0)&~seen)
            assert seen.all()
            return L
        single,multi,fail = Counter(),Counter(),Counter()
        good,live = [],[]
        def test(M,L,rels):
            b,c = [],[]
            for i,lev in enumerate(L):
                for j,out in ((i-1,c),(i+1,b)):
                    if 0<=j<len(L):
                        v = M[np.ix_(lev,L[j])].sum(axis=1)
                        if np.any(v!=v[0]):
                            fail[i] += 1
                            return
                        out.append(int(v[0]))
            good.append((rels,(tuple(b),tuple(c))))
        for j in range(1,r):
            t = int(rev[j])
            if t<j:
                continue
            M = Q[j] if j==t else Q[j]+Q[t]
            assert np.array_equal(sizes[:,None]*M,(sizes[:,None]*M).T)
            L = layers(M)
            d = len(L)-1
            single[d] += 1
            if d>=5:
                rel = tuple(sorted({j,t}))
                live.append((rel,M))
                test(M,L,(rel,))
        def extend(start,M,rels):
            for z in range(start,len(live)):
                rel,extra = live[z]
                both = M+extra
                L = layers(both)
                d = len(L)-1
                multi[d] += 1
                if d>=5:
                    test(both,L,rels+(rel,))
                    extend(z+1,both,rels+(rel,))
        for z,(rel,M) in enumerate(live):
            extend(z+1,M,(rel,))
        print("  primitive",name,"degree,rank",n,r,"N(K), K type",typ,
              "single d",dict(sorted(single.items())),"multi d",dict(sorted(multi.items())),
              "first nonuniform shell",dict(sorted(fail.items())),"DR",len(good),flush=True)
        for rels,arr in good:
            print("  normalizer-defining permutations",[E[t].tolist() for t in gen],
                  "orbital transporters",[[E[reps[seeds[j]]].tolist() for j in rel] for rel in rels],
                  "array",arr,"P,theta interval,R,signs",certificate(arr),flush=True)
        tot.update(actions=1,singles=sum(single.values()),multi=sum(multi.values()),
                   covered=(1<<sum(single.values()))-1,
                   d_ge5=len(good)+sum(fail.values()),DR=len(good))
    print(name,"totals",dict(tot),flush=True)
    return tot

total = Counter()
for label,S,N in [("A7",alternating(7),2520),("A8",alternating(8),20160),
                  ("PSL3(3)",natural("L",3),5616),("PSU3(3)",natural("U",3),6048),
                  ("PSL3(4)",natural("L",4),20160),("PSp4(3)",natural("Sp",3),25920),
                  ("PSU3(4)",natural("U",4),62400)]:
    total.update(run(label,S,N))
print("complete simple-group slice, labelled totals",dict(total),flush=True)
```
