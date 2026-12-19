```python
from collections import Counter, deque
from itertools import combinations
import numpy as np
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup

# Construct HS and HS:2 on the Higman-Sims graph, then test their
# in-window actions on pairs and triples, including the M22 stabilizers.
x = sp.Symbol("x")
f = sp.Poly(x**11+x**9+x**7+x**6+x**5+x+1, x, modulus=2)
assert (sp.Poly(x**23-1,x,modulus=2) % f).is_zero
g = sum(int(f.nth(j))%2 << j for j in range(12))
words = [0]
for j in range(12):
    words += [w ^ (g<<j) for w in words]
octads = [w | ((w.bit_count()%2)<<23) for w in words if w.bit_count() in (7,8)]
blocks = sorted(w & ((1<<22)-1) for w in octads if w>>22 == 3)
assert len(blocks)==77
A = np.zeros((100,100),dtype=np.int16)
A[99,:22] = A[:22,99] = 1
for i,a in enumerate(blocks,22):
    A[i,:22] = A[:22,i] = [(a>>j)&1 for j in range(22)]
    A[i,22:99] = [int(not(a&b)) for b in blocks]
assert np.array_equal(A,A.T) and np.all(A.sum(axis=1)==22)
assert np.array_equal(A@A,16*np.eye(100,dtype=int)+6*(1-A))

def local_design(root):
    P = np.flatnonzero(A[root])
    B = np.flatnonzero((A[root]==0) & (np.arange(100)!=root))
    inc = A[np.ix_(B,P)].astype(np.int32)
    assert np.all(inc.sum(axis=1)==6)
    return P,B,inc
P0,B0,D0 = local_design(99)
weights = 1<<np.arange(22)
signatures = [np.sort(D0[:,:j] @ weights[:j]) for j in range(23)]
rng = np.random.default_rng(660)
def automorphism(target):
    P,B,D = local_design(target)
    trial = rng.permutation(22).tolist()
    def match(seq,mask,codes):
        j = len(seq)
        if j==22:
            return seq,codes
        for t in trial:
            if mask>>t&1:
                continue
            z = codes + (D[:,t]<<j)
            if np.array_equal(np.sort(z),signatures[j+1]):
                ans = match(seq+[t],mask|(1<<t),z)
                if ans is not None:
                    return ans
        return None
    ans = match([],0,np.zeros(77,dtype=np.int32))
    assert ans is not None
    seq,codes = ans
    lab = {int(w):int(b) for b,w in zip(B,codes)}
    p = np.empty(100,dtype=np.uint8)
    p[99],p[P0],p[B0] = target,P[seq],[lab[int(w)] for w in D0@weights]
    assert np.unique(p).size==100 and np.array_equal(A[np.ix_(p,p)],A)
    return p

def group(S):
    return PermutationGroup([Permutation(g.tolist()) for g in S])
M,M2 = [],[]
K,K2 = group([np.arange(22)]),group([np.arange(22)])
for _ in range(90):
    v = automorphism(99)
    w = v[v]
    if not K.contains(Permutation(w[:22].tolist())):
        M.append(w)
        K = group([z[:22] for z in M])
    if not K2.contains(Permutation(v[:22].tolist())):
        M2.append(v)
        K2 = group([z[:22] for z in M2])
    if K.order()==443520 and K2.order()==887040:
        break
assert K.order()==443520 and K2.order()==887040
h = automorphism(0)
HS = M+[h[z[np.argsort(h)]] for z in M]
HS2 = M2+[h]
assert group(HS).order()==44352000 and group(HS2).order()==88704000
print("Verified HS graph and group orders for M22, M22:2, HS, HS:2",flush=True)

def certificate(arr):
    b,c = arr
    d,k = len(b),b[0]
    B,C = (*b,0),(0,*c)
    a = [k-i-j for i,j in zip(B,C)]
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
        signs = tuple(map(sign,pol))
        tests.append((i,signs))
        if signs==(1,1):
            print("STRICT WIN cross products",[t.as_expr() for t in pol],flush=True)
    scores = [sp.cancel(i*i*(1-u[1].as_expr())/(1-u[i].as_expr()))
              for i in range(d//2+1,d+1)]
    return sp.factor(P.as_expr()),(lo,hi),[t.subs(x,lo) if lo==hi else t for t in scores],tests

def screen(Q,sizes):
    r = len(Q)
    assert np.all(Q.sum(axis=2)==sizes[:,None])
    assert np.all((Q[:,:,0]>0).sum(axis=1)==1)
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
        assert seen.all()
        return L
    hist,multi,good = Counter(),Counter(),[]
    def test(M,L,rels):
        b,c = [],[]
        for i,lev in enumerate(L):
            for j,out in ((i-1,c),(i+1,b)):
                if 0<=j<len(L):
                    v = M[np.ix_(lev,L[j])].sum(axis=1)
                    if np.any(v!=v[0]):
                        return
                    out.append(int(v[0]))
        good.append((rels,(tuple(b),tuple(c))))
    live = []
    for j in range(1,r):
        t = int(rev[j])
        if t<j:
            continue
        M = Q[j] if j==t else Q[j]+Q[t]
        assert np.array_equal(sizes[:,None]*M,(sizes[:,None]*M).T)
        L = shells(M)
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
            L = shells(both)
            d = len(L)-1
            multi[d] += 1
            if d>=5:
                test(both,L,names+(rel,))
                extend(z+1,both,names+(rel,))
    for z,(rel,M) in enumerate(live):
        extend(z+1,M,(rel,))
    return hist,multi,good

def rank_sets(W):
    a = W.astype(np.int32)
    val = a[:,0]+a[:,1]*(a[:,1]-1)//2
    if a.shape[1]==3:
        t = a[:,2]
        val += t*(t-1)*(t-2)//6
    return val

def test_orbit(S,N,V,glob,pts,edges):
    n = len(pts)
    # Rule out block systems visible from the orbit of a distinguished
    # member of the subset (e.g. the centre of an induced 2-path).
    natural = np.full(100,-1,dtype=np.int32)
    for seed in range(100):
        if natural[seed]>=0:
            continue
        natural[seed] = seed
        queue = [seed]
        for j in queue:
            for g in S:
                z = int(g[j])
                if natural[z]<0:
                    natural[z] = seed
                    queue.append(z)
    colors = natural[V]*4 + A[V[:,:,None],V[:,None,:]].sum(axis=2)
    for t in np.unique(colors[0]):
        selected = colors==t
        if np.all(selected.sum(axis=1)==1) and np.unique(V[selected]).size>1:
            return "imprimitive",None
    loc = np.full(len(glob),-1,dtype=np.int32)
    loc[pts] = np.arange(n)
    acts = [loc[e[pts]] for e in edges]
    T = np.empty((n,100),dtype=np.uint8)
    T[0] = np.arange(100)
    hit = np.zeros(n,dtype=bool)
    hit[0] = True
    queue = [0]
    for i in queue:
        for g,v in zip(S,acts):
            j = v[i]
            if not hit[j]:
                hit[j] = True
                T[j] = g[T[i]]
                queue.append(j)
    assert hit.all()
    def image(g):
        return loc[rank_sets(np.sort(g[V],axis=1))]
    inv = np.argsort(T,axis=1).astype(np.uint8)
    sch = np.unique(np.vstack([np.take_along_axis(inv[v],g[T],axis=1)
                              for g,v in zip(S,acts)]),axis=0)
    H = group([np.arange(100)])
    hgens = []
    for j in rng.permutation(len(sch)):
        z = sch[j]
        p = Permutation(z.tolist())
        if not H.contains(p):
            H = PermutationGroup([*H.generators,p])
            hgens.append(image(z))
            if H.order()*n==N:
                break
    assert H.order()*n==N
    labels = np.full(n,-1,dtype=np.int32)
    seeds,sizes = [],[]
    for i in range(n):
        if labels[i]>=0:
            continue
        h = len(seeds)
        seeds.append(i)
        labels[i] = h
        queue = [i]
        for j in queue:
            for v in hgens:
                z = v[j]
                if labels[z]<0:
                    labels[z] = h
                    queue.append(z)
        sizes.append(len(queue))
    r = len(seeds)
    if r<6:
        return "rank<6",None
    # Connected components of an orbital are the invariant equivalence
    # closure of its base pair. Test before allocating a rank-cubed tensor.
    def universal(i):
        ds = list(range(n))
        def root(v):
            while ds[v]!=v:
                ds[v] = ds[ds[v]]
                v = ds[v]
            return v
        count = n
        queue = deque([(0,i)])
        while queue:
            u,v = queue.popleft()
            a,b = root(u),root(v)
            if a!=b:
                ds[a] = b
                count -= 1
                if count==1:
                    return True
                queue.extend((int(g[u]),int(g[v])) for g in acts)
        return False
    if not all(universal(seeds[h]) for h in sorted(range(1,r),key=sizes.__getitem__)):
        return "imprimitive",None
    Q = np.empty((r,r,r),dtype=np.int16)
    for h,v in enumerate(seeds):
        dest = image(T[v])
        assert dest[0]==v and np.unique(dest).size==n
        Q[:,h,:] = np.bincount(r*labels+labels[dest],minlength=r*r).reshape(r,r)
    hist,multi,good = screen(Q,np.array(sizes))
    return "screened",(r,hist,multi,good,V[seeds])

total = Counter()
for label,S,N in [("HS",HS,44352000),("HS:2",HS2,88704000),
                  ("M22",M,443520),("M22:2",M2,887040)]:
    group_counts = Counter()
    for k in (2,3):
        V = np.array(list(combinations(range(100),k)),dtype=np.uint8)
        V = V[np.argsort(rank_sets(V))]
        assert np.array_equal(rank_sets(V),np.arange(len(V)))
        edges = [rank_sets(np.sort(g[V],axis=1)) for g in S]
        seen = np.zeros(len(V),dtype=bool)
        for i in range(len(V)):
            if seen[i]:
                continue
            seen[i] = True
            pts = [i]
            for j in pts:
                for e in edges:
                    z = e[j]
                    if not seen[z]:
                        seen[z] = True
                        pts.append(int(z))
            if not 257<=len(pts)<=4095:
                continue
            pts = np.array(pts)
            status,out = test_orbit(S,N,V[pts],V,pts,edges)
            group_counts[status] += 1
            if out is None:
                continue
            r,hist,multi,good,reps = out
            print(label,k,"base",V[i].tolist(),"degree,rank",len(pts),r,
                  "single d",dict(sorted(hist.items())),"multi d",dict(sorted(multi.items())),
                  "DR",len(good),flush=True)
            for rels,arr in good:
                print("  orbital reps",[[reps[j].tolist() for j in rel] for rel in rels],
                      "array",arr,"P,theta interval,R,signs",certificate(arr),flush=True)
            total.update(actions=1,singles=sum(hist.values()),multi=sum(multi.values()),
                         covered=(1<<sum(hist.values()))-1,
                         d_ge5=sum(v for d,v in (hist+multi).items() if d>=5),DR=len(good))
    print(label,"in-window subset orbits",dict(group_counts),flush=True)
print("HS batch totals (labelled actions)",dict(total),flush=True)
```
