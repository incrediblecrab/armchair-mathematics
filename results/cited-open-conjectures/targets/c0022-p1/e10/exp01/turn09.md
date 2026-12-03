```python
from collections import Counter
from itertools import product
from math import gcd
import numpy as np
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup

# Non-parabolic actions of PSL(3,q): coordinate triangles, Singer triangle
# normalizers, and nonsingular conics. Also include the point-line duality
# extension acting on antiflags; its socle alone is imprimitive there.
def plane(q):
    v = np.arange(q, dtype=np.int32)
    if q == 4:
        add = v[:,None] ^ v
        mul = np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]])
        neg = v
        basis = [1,2]
    else:
        add = (v[:,None]+v) % q
        mul = (v[:,None]*v) % q
        neg = (-v) % q
        basis = [1]
    inv = (mul == 1).argmax(axis=1)
    pts = np.array([a for a in product(range(q),repeat=3)
                    if next((i for i in a if i),0)==1],dtype=np.int32)
    lookup = np.full(q**3,-1,dtype=np.int32)
    lookup[pts @ np.array([q*q,q,1])] = np.arange(len(pts))
    def point(a):
        s = a[np.arange(len(a)), (a != 0).argmax(axis=1)]
        out = lookup[mul[a,inv[s,None]] @ np.array([q*q,q,1])]
        assert np.all(out >= 0)
        return out
    n = len(pts)
    gens, dual = [],[]
    for t in basis:
        a,b = pts.copy(),pts.copy()
        a[:,0] = add[a[:,0],mul[t,a[:,1]]]
        b[:,1] = add[b[:,1],mul[neg[t],b[:,0]]]
        gens.append(point(a))
        dual.append(point(b))
    perm = point(pts[:,[1,2,0]])
    gens.append(perm)
    dual.append(perm)
    anti = [np.r_[g,n+h] for g,h in zip(gens,dual)]
    anti.append(np.r_[n+np.arange(n),np.arange(n)])
    axes = tuple(int(i) for i in np.flatnonzero((pts != 0).sum(axis=1)==1))
    conic = tuple(int(i) for i in np.flatnonzero(mul[pts[:,0],pts[:,2]] == mul[pts[:,1],pts[:,1]]))
    return gens,anti,axes,conic

def order_of(p):
    seen = np.zeros(len(p),dtype=bool)
    ans = 1
    for i in range(len(p)):
        if not seen[i]:
            z,l = i,0
            while not seen[z]:
                seen[z] = True
                z,l = p[z],l+1
            ans = ans*l//gcd(ans,l)
    return ans

def action(label,gens,N,n,base,torus=0):
    gens = [np.array(g,dtype=np.int16) for g in gens]
    ident = np.arange(len(gens[0]),dtype=np.int16)
    V,T,pos = [],[],{}
    def register(v):
        j = len(V)
        V.append(v)
        if torus:
            w = ident
            for i in range(1,torus):
                w = v[w]
                if gcd(i,torus)==1:
                    k = w.tobytes()
                    assert k not in pos
                    pos[k] = j
        else:
            pos[v.tobytes()] = j
    if torus:
        rng = np.random.default_rng(921)
        v = ident
        for _ in range(100000):
            v = gens[rng.integers(len(gens))][v]
            if order_of(v)==torus:
                break
        else:
            raise ValueError("Singer generator not found")
        register(v)
        def transform(g,gi,v):
            return g[v[...,gi]]
    else:
        register(np.sort(np.array(base,dtype=np.int16)))
        def transform(g,gi,v):
            return np.sort(g[v],axis=-1)
    T.append(ident)
    inverses = [np.argsort(g) for g in gens]
    edges = []
    for i,v in enumerate(V):
        row = []
        for g,gi in zip(gens,inverses):
            w = transform(g,gi,v)
            j = pos.get(w.tobytes())
            if j is None:
                j = len(V)
                assert j < n, (label,"orbit larger than predicted",n)
                register(w)
                T.append(g[T[i]])
            row.append(j)
        edges.append(row)
    assert len(V)==n, (label,len(V),n)
    V,T,edges = np.array(V),np.array(T),np.array(edges)
    def image(g):
        W = transform(g,np.argsort(g),V)
        return np.fromiter((pos[v.tobytes()] for v in W),dtype=np.int32,count=n)
    inv = np.argsort(T,axis=1)
    schreier = np.unique(np.vstack([
        np.take_along_axis(inv[edges[:,j]],g[T],axis=1)
        for j,g in enumerate(gens)]),axis=0)
    H = PermutationGroup([Permutation(ident.tolist())])
    chosen = []
    for ix in np.random.default_rng(731).permutation(len(schreier)):
        g = schreier[ix].astype(np.int16)
        h = Permutation(g.tolist())
        if not H.contains(h):
            H = PermutationGroup([*H.generators,h])
            chosen.append(image(g))
            if n*H.order()==N:
                break
    assert n*H.order()==N, (label,"stabilizer order",n,H.order(),N)
    color = np.full(n,-1,dtype=np.int32)
    seeds,sizes = [],[]
    for i in range(n):
        if color[i] >= 0:
            continue
        j = len(seeds)
        seeds.append(i)
        queue = [i]
        color[i] = j
        for z in queue:
            for g in chosen:
                w = g[z]
                if color[w] < 0:
                    color[w] = j
                    queue.append(w)
        sizes.append(len(queue))
    r = len(seeds)
    if r < 6:
        return r,None,None,None
    Q = np.empty((r,r,r),dtype=np.int32)
    for h,v in enumerate(seeds):
        dest = image(T[v])
        assert dest[0]==v and np.unique(dest).size==n
        Q[:,h,:] = np.bincount(r*color+color[dest],minlength=r*r).reshape(r,r)
    return r,Q,np.array(sizes),[tuple(map(int,V[i])) for i in seeds]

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
            if 0 <= j < len(L):
                vals = M[np.ix_(lev,L[j])].sum(axis=1)
                if np.any(vals != vals[0]):
                    return None,(i,j,int(vals.min()),int(vals.max()))
                out.append(int(vals[0]))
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
        cross = [i*i*(one-u[e])-e*e*(one-u[i]) for e in (d-1,d)]
        signs = tuple(map(sign,cross))
        tests.append((i,signs))
        if signs==(1,1):
            print("STRICT WIN cross products",[t.as_expr() for t in cross],flush=True)
    scores = [sp.cancel(i*i*(1-u[1].as_expr())/(1-u[i].as_expr()))
              for i in range(d//2+1,d+1)]
    return sp.factor(P.as_expr()),(lo,hi),scores,tests

total = Counter()
def screen(label,gens,N,n,base,torus=0):
    if not 257 <= n <= 4095:
        return
    r,Q,sizes,names = action(label,gens,N,n,base,torus)
    if Q is None:
        print(label,"degree",n,"rank",r,"excluded",flush=True)
        return
    rev = Q[:,:,0].argmax(axis=1)
    assert np.all((Q[:,:,0] != 0).sum(axis=1)==1)
    assert np.array_equal(rev[rev],np.arange(r))
    live,good,failures = [],[],Counter()
    hist,multi = Counter(),Counter()
    def test(M,L,rels):
        arr,fail = intersection(M,L)
        if fail:
            failures[fail[0]] += 1
        else:
            good.append((rels,arr))
    for j in range(1,r):
        t = int(rev[j])
        if t < j:
            continue
        M = Q[j] if j==t else Q[j]+Q[t]
        assert np.array_equal(sizes[:,None]*M,(sizes[:,None]*M).T)
        L,connected = shells(M)
        if not connected:
            print(label,"degree",n,"rank",r,"imprimitive, orbital",j,flush=True)
            return
        d = len(L)-1
        hist[d] += 1
        if d >= 5:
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
            if d >= 5:
                test(both,L,names+(rel,))
                extend(z+1,both,names+(rel,))
    for z,(rel,M) in enumerate(live):
        extend(z+1,M,(rel,))
    print(label,"degree,rank",n,r,"single diam",dict(sorted(hist.items())),
          "multi diam visited",dict(sorted(multi.items())),
          "first nonuniform shell",dict(sorted(failures.items())),"DR",len(good),flush=True)
    for rels,arr in good:
        print("  base",names[0],"orbital reps",tuple(tuple(names[j] for j in rel) for rel in rels),
              "array",arr,"P,theta interval,R,signs",certificate(arr),flush=True)
    total.update(actions=1,singles=sum(hist.values()),multi_visited=sum(multi.values()),
                 unions_covered=(1<<sum(hist.values()))-1,
                 d_ge5=sum(failures.values())+len(good),DR=len(good))

for q in (2,3,4,5,7):
    gens,anti,axes,conic = plane(q)
    v = q*q+q+1
    h = gcd(3,q-1)
    N = q**3*(q**3-1)*(q*q-1)//h
    screen(("PSL3",q,"triangle"),gens,N,v*(v-1)*q*q//6,axes)
    screen(("PSL3",q,"conic"),gens,N,q*q*(q**3-1)//h,conic)
    screen(("PSL3",q,"Singer normalizer"),gens,N,N//(3*(v//h)),None,v//h)
    screen(("PSL3+duality",q,"antiflag"),anti,2*N,v*q*q,(axes[0],v+axes[0]))
print("projective-plane batch totals",dict(total),flush=True)
```
