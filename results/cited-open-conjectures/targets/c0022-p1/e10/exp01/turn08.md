```python
from collections import Counter
import numpy as np
import sympy as sp

# Suzuki's simple group Sz(8) on its 65-point ovoid. Its three maximal
# torus normalizers give primitive degrees 2080, 1456 and 560.
q, degree = 8, 65
def times(a,b):
    v = 0
    while b:
        if b & 1:
            v ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 0b1011
    return v
mul = np.array([[times(a,b) for b in range(q)] for a in range(q)])
inv = np.argmax(mul == 1,axis=1)
sq = mul.diagonal()
tau = sq[sq]
x,y = np.divmod(np.arange(64),8)
f = mul[tau[x],sq[x]] ^ mul[x,y] ^ tau[y]
assert np.flatnonzero(f == 0).tolist() == [0]
def affine(u,v):
    return np.append(8*u+v,64).astype(np.uint8)
shifts = [affine(x^a, y^b^mul[tau[a],x]) for a,b in ((1,0),(0,1))]
diag = affine(mul[2,x],mul[mul[2,tau[2]],y])
swap = np.append(8*mul[y,inv[f]] + mul[x,inv[f]],0).astype(np.uint8)
swap[0] = 64
identity = np.arange(degree,dtype=np.uint8)
gens = [*shifts,diag,swap]
assert all(np.array_equal(np.sort(g),identity) for g in gens)
assert np.array_equal(swap[swap],identity)

elts = [identity]
known = {identity.tobytes()}
for v in elts:
    for s in gens:
        w = s[v]
        k = w.tobytes()
        if k not in known:
            known.add(k)
            elts.append(w)
assert len(elts) == 29120
E = np.array(elts)
base = [64,0,1]
def key(images):
    a,b,c = np.moveaxis(images.astype(np.int32),-1,0)
    return (a*degree+b)*degree+c
keys = key(E[:,base])
assert len(np.unique(keys)) == len(E)
lookup = np.full(degree**3,-1,dtype=np.int32)
lookup[keys] = np.arange(len(E))

def coset_quotient(prime,expected):
    a = None
    for v in E[1:]:
        w = v
        for j in range(1,prime):
            w = v[w]
        if np.array_equal(w,identity):
            a = v
            break
    assert a is not None
    powers = [identity]
    for j in range(1,prime):
        powers.append(a[powers[-1]])
    mask = np.zeros(len(E),dtype=bool)
    # g normalizes <a> iff g*a=a^j*g. A base suffices to test equality.
    left = E[:,a[base]]
    for t in powers[1:]:
        mask |= np.all(left == t[E[:,base]],axis=1)
    H = E[mask]
    assert len(H) == expected
    coset = np.full(len(E),-1,dtype=np.int32)
    reps = []
    for h,v in enumerate(E):
        if coset[h] < 0:
            members = lookup[key(v[H[:,base]])]
            assert np.all(members >= 0) and np.all(coset[members] < 0)
            coset[members] = len(reps)
            reps.append(h)
    V = E[reps][:,base]
    n = len(V)
    assert n*len(H) == len(E)
    color = np.full(n,-1,dtype=np.int32)
    seeds,sizes = [],[]
    for h in range(n):
        if color[h] >= 0:
            continue
        orb = np.unique(coset[lookup[key(H[:,V[h]])]])
        assert np.all(color[orb] < 0)
        color[orb] = len(seeds)
        seeds.append(h)
        sizes.append(len(orb))
    r = len(seeds)
    Q = np.empty((r,r,r),dtype=np.int16)
    for h,i in enumerate(seeds):
        dest = coset[lookup[key(E[reps[i]][V])]]
        assert dest[0] == i and np.unique(dest).size == n
        Q[:,h,:] = np.bincount(r*color+color[dest],minlength=r*r).reshape(r,r)
    names = [tuple(map(int,V[i])) for i in seeds]
    return Q,np.array(sizes),names,tuple(map(int,a[base]))

def quotient_rows(M):
    return [int.from_bytes(b.tobytes(),"little")
            for b in np.packbits(M != 0,axis=1,bitorder="little")]
def indices(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b
def shells(rows):
    seen = front = 1
    L = []
    while front:
        L.append(front)
        reach = 0
        for i in indices(front):
            reach |= rows[i]
        front = reach & ~seen
        seen |= front
    assert seen == (1 << len(rows))-1
    return L
def array(M,L):
    b,c = [],[]
    L = [list(indices(u)) for u in L]
    for i,lev in enumerate(L):
        for j,acc in ((i-1,c),(i+1,b)):
            if 0 <= j < len(L):
                vals = M[np.ix_(lev,L[j])].sum(axis=1)
                if np.any(vals != vals[0]):
                    return None
                acc.append(int(vals[0]))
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
        signs = tuple(map(sign,z))
        tests.append((i,signs))
        if signs == (1,1):
            print("STRICT WIN cross products",[t.as_expr() for t in z],flush=True)
    scores = [sp.cancel(i*i*(1-u[1].as_expr())/(1-u[i].as_expr()))
              for i in range(d//2+1,d+1)]
    return sp.factor(P.as_expr()),(lo,hi),scores,tests

tot = Counter()
for prime,hsize in ((13,52),(5,20),(7,14)):
    Q,sizes,names,torus_gen = coset_quotient(prime,hsize)
    r = len(Q)
    rev = Q[:,:,0].argmax(axis=1)
    assert np.all((Q[:,:,0] > 0).sum(axis=1)==1)
    assert np.array_equal(rev[rev],np.arange(r))
    live,good = [],[]
    hist,multi = Counter(),Counter()
    for j in range(1,r):
        t = int(rev[j])
        if t < j:
            continue
        M = Q[j] if j==t else Q[j]+Q[t]
        assert np.array_equal(sizes[:,None]*M,(sizes[:,None]*M).T)
        rows = quotient_rows(M)
        L = shells(rows)
        d = len(L)-1
        hist[d] += 1
        if d >= 5:
            rel = tuple(sorted({j,t}))
            live.append((rel,rows,M))
            arr = array(M,L)
            if arr:
                good.append(((rel,),arr))
    def extend(start,rows,mat,rels):
        for z in range(start,len(live)):
            rel,other,add = live[z]
            both = [a|b for a,b in zip(rows,other)]
            L = shells(both)
            d = len(L)-1
            multi[d] += 1
            if d >= 5:
                M = mat+add
                arr = array(M,L)
                if arr:
                    good.append((rels+(rel,),arr))
                extend(z+1,both,M,rels+(rel,))
    for z,(rel,rows,M) in enumerate(live):
        extend(z+1,rows,M,(rel,))
    print("Sz(8)/N(C_p) p,degree,rank",prime,sum(sizes),r,
          "single diam",dict(sorted(hist.items())),
          "multi diam visited",dict(sorted(multi.items())),"DR",len(good),flush=True)
    for rels,arr in good:
        print("  torus generator images of (64,0,1)",torus_gen,
              "coset rep images",tuple(tuple(names[j] for j in rel) for rel in rels),
              "array",arr,"P,theta interval,R,signs",certificate(arr),flush=True)
    tot.update(actions=1,singles=sum(hist.values()),multi_visited=sum(multi.values()),
               unions_covered=(1<<sum(hist.values()))-1,
               d_ge5=sum(v for d,v in (hist+multi).items() if d>=5),DR=len(good))
print("Suzuki totals",dict(tot),flush=True)
```
