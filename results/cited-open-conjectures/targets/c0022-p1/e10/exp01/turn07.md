```python
from collections import Counter
from math import gcd
import numpy as np
import sympy as sp

# PSL(2,q) on the orbit of a projective F_s-subline, q=s^e with e prime.
# For odd s and even e the two PSL orbits are conjugate by PGL, so one
# representative covers both orbital-union searches up to graph isomorphism.
def field(p, f):
    q = p**f
    digits = (np.arange(q)[:, None] // (p**np.arange(f))) % p
    x = sp.Symbol("x")
    mod = next(z for z in digits if z[0] and
               sp.Poly.from_list([1, *map(int, z[::-1])], x, modulus=p).is_irreducible)
    powers = p**np.arange(f)
    add = (((digits[:, None, :] + digits[None, :, :]) % p) @ powers).astype(np.int32)
    conv = np.zeros((2*f-1,q,q), dtype=np.int32)
    for i in range(f):
        for j in range(f):
            conv[i+j] += digits[:,i,None]*digits[:,j]
    for i in range(2*f-2,f-1,-1):
        for j in range(f):
            conv[i-f+j] -= (conv[i] % p)*mod[j]
    mul = np.einsum("i,ijk->jk",powers,conv[:f] % p).astype(np.int32)
    neg = (add == 0).argmax(axis=1)
    inv = (mul == 1).argmax(axis=1)
    assert np.all(mul[np.arange(1,q),inv[1:]] == 1)
    def power(a,b):
        ans = np.ones_like(a)
        while b:
            if b & 1:
                ans = mul[ans,a]
            a = mul[a,a]
            b //= 2
        return ans
    return add,mul,neg,inv,power

def action(s,e,p,f,expected):
    q = s**e
    add,mul,neg,inv,power = field(p,f*e)
    pts = np.arange(q)
    sub = pts[power(pts,s) == pts]
    assert len(sub) == s
    def translation(t):
        return np.append(add[t],q).astype(np.uint16)
    inversion = np.array([q,*neg[inv[1:]],0],dtype=np.uint16)
    # Elementary upper and lower unipotents generate PSL(2,q).
    G = [translation(p**j) for j in range(f*e)] + [inversion]
    H = [translation(t) for t in sub[1:]] + [inversion]
    if p != 2 and e % 2 == 0:
        t = next(t for t in sub[1:] if power(t,(s-1)//2) != 1)
        assert power(t,(q-1)//2) == 1
        H.append(np.append(mul[t],q).astype(np.uint16))
    # The set stabilizer in PGL(2,q) is PGL(2,s), since a projectivity
    # taking three subline points to subline points agrees with one over F_s.
    base = np.array([*sub,q],dtype=np.uint16)
    assert all(np.array_equal(np.sort(h[base]),base) for h in H)
    V = [base]
    T = [np.arange(q+1,dtype=np.uint16)]
    ix = {base.tobytes():0}
    for i,v in enumerate(V):
        for g in G:
            w = np.sort(g[v])
            key = w.tobytes()
            if key not in ix:
                ix[key] = len(V)
                V.append(w)
                T.append(g[T[i]])
    assert len(V) == expected
    V = np.array(V)
    def image(g):
        W = np.sort(g[V],axis=1)
        return np.fromiter((ix[w.tobytes()] for w in W),dtype=np.int32,count=len(V))
    hgens = [image(h) for h in H]
    color = np.full(len(V),-1,dtype=np.int32)
    reps,sizes = [],[]
    for i in range(len(V)):
        if color[i] >= 0:
            continue
        j = len(reps)
        reps.append(i)
        queue = [i]
        color[i] = j
        for v in queue:
            for h in hgens:
                w = h[v]
                if color[w] < 0:
                    color[w] = j
                    queue.append(w)
        sizes.append(len(queue))
    r = len(reps)
    Q = np.empty((r,r,r),dtype=np.int32)
    for h,v in enumerate(reps):
        dest = image(T[v])
        assert dest[0] == v
        Q[:,h,:] = np.bincount(r*color+color[dest],minlength=r*r).reshape(r,r)
    return Q,np.array(sizes),[tuple(map(int,V[v])) for v in reps]

def layers(M):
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
    for i,row in enumerate(L):
        for j,acc in ((i-1,c),(i+1,b)):
            if 0 <= j < len(L):
                v = M[np.ix_(row,L[j])].sum(axis=1)
                if np.any(v != v[0]):
                    return None
                acc.append(int(v[0]))
    return tuple(b),tuple(c)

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
    def sign(q):
        if lo==hi:
            return int(sp.sign(q.eval(lo)))
        if q.is_zero or P.gcd(q).count_roots(lo,hi):
            return 0
        l,h = lo,hi
        while q.count_roots(l,h):
            l,h = P.refine_root(l,h,steps=4)
        return int(sp.sign(q.eval((l+h)/2)))
    tests = []
    for i in range(d//2+1,d-1):
        polys = [i*i*(one-u[t])-t*t*(one-u[i]) for t in (d-1,d)]
        tests.append((i,tuple(map(sign,polys))))
        if tests[-1][1] == (1,1):
            print("STRICT WIN cross products",[z.as_expr() for z in polys],flush=True)
    scores = tuple(sp.cancel(i*i*(1-u[1].as_expr())/(1-u[i].as_expr()))
                   for i in range(d//2+1,d+1))
    return sp.factor(P.as_expr()),(lo,hi),scores,tests

def screen(Q,sizes,reps):
    r = len(Q)
    rev = Q[:,:,0].argmax(axis=1)
    assert np.all((Q[:,:,0] != 0).sum(axis=1) == 1)
    assert np.array_equal(rev[rev],np.arange(r))
    live,good = [],[]
    hist,multi = Counter(),Counter()
    for j in range(1,r):
        t = int(rev[j])
        if t < j:
            continue
        M = Q[j] if j==t else Q[j]+Q[t]
        assert np.array_equal(sizes[:,None]*M,(sizes[:,None]*M).T)
        L,connected = layers(M)
        if not connected:
            print("imprimitive: disconnected symmetrized orbital",j,flush=True)
            return
        d = len(L)-1
        hist[d] += 1
        if d >= 5:
            rel = tuple(sorted({j,t}))
            live.append((rel,M))
            arr = intersection(M,L)
            if arr:
                good.append(((rel,),arr))
    def extend(start,M,names):
        for z in range(start,len(live)):
            rel,extra = live[z]
            both = M+extra
            L,connected = layers(both)
            assert connected
            d = len(L)-1
            multi[d] += 1
            if d >= 5:
                arr = intersection(both,L)
                if arr:
                    good.append((names+(rel,),arr))
                extend(z+1,both,names+(rel,))
    for z,(rel,M) in enumerate(live):
        extend(z+1,M,(rel,))
    print("rank",r,"single diam",dict(sorted(hist.items())),
          "multi diam visited",dict(sorted(multi.items())),"DR",len(good),flush=True)
    for rels,arr in good:
        print("base",reps[0],"orbital reps",tuple(tuple(reps[j] for j in rel) for rel in rels),
              "array",arr,"P,theta interval,R,interior signs",certificate(arr),flush=True)
    return Counter(actions=1,singles=sum(hist.values()),multi_visited=sum(multi.values()),
                   unions_covered=(1<<sum(hist.values()))-1,
                   d_ge5=sum(v for d,v in (hist+multi).items() if d>=5),DR=len(good))

tot = Counter()
# n >= s(s^2+1)/2 even at the smallest allowed extension degree.
s = 2
while s*(s*s+1) <= 8190:
    fac = sp.factorint(s)
    if len(fac) == 1:
        (p,f), = fac.items()
        e = 2
        while True:
            q = s**e
            Horder = s*(s*s-1)//(gcd(2,s-1) if e%2 else 1)
            Gorder = q*(q*q-1)//gcd(2,q-1)
            n,rem = divmod(Gorder,Horder)
            assert rem == 0
            if n > 4095:
                break
            if n >= 257:
                print("PSL subline q,s,e,degree",q,s,e,n,flush=True)
                Q,sizes,reps = action(s,e,int(p),int(f),n)
                if len(Q) >= 6:
                    stats = screen(Q,sizes,reps)
                    if stats:
                        tot.update(stats)
                else:
                    print("rank",len(Q),"excluded",flush=True)
            e = int(sp.nextprime(e))
    s += 1
print("subfield batch totals",dict(tot),flush=True)
```
