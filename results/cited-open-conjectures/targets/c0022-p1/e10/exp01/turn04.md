```python
from collections import Counter
from itertools import combinations, product
from math import comb, factorial
import numpy as np
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup

# A_m acting on subsets, uniform partitions, affine planes, and Witt designs.
# Use the actual object orbit; do not assume its stabilizer, rank, or primitivity.
def mask(S):
    return sum(1 << int(i) for i in S)

def cycle(m, seq):
    g = np.arange(m)
    for a,b in zip(seq,seq[1:]+seq[:1]):
        g[a] = b
    return g

def lookup(g):
    v = np.zeros(1 << len(g), dtype=np.uint16)
    for i,j in enumerate(g):
        v[1<<i:2<<i] = v[:1<<i] | (1 << int(j))
    return v

def action(m, blocks):
    gens = [cycle(m,list(range(0 if m%2 else 1,m))),cycle(m,[0,1,2])]
    tabs = [lookup(g) for g in gens]
    V = [np.array(sorted(blocks),dtype=np.uint16)]
    pos = {V[0].tobytes():0}
    T = [np.arange(m)]
    edges = []
    for h,v in enumerate(V):
        row = []
        for g,tab in zip(gens,tabs):
            w = np.sort(tab[v])
            key = w.tobytes()
            z = pos.get(key)
            if z is None:
                z = len(V)
                pos[key] = z
                V.append(w)
                T.append(g[T[h]])
            row.append(z)
        edges.append(row)
    n = len(V)
    assert 257 <= n <= 4095
    V,T,edges = np.array(V),np.array(T),np.array(edges)
    def image(g):
        w = lookup(g)[V]
        w.sort(axis=1)
        return np.fromiter((pos[v.tobytes()] for v in w),dtype=np.int32,count=n)

    # Schreier generators on the small natural domain. Stop only when
    # orbit-stabilizer proves that the selected generators give the full H.
    invT = np.argsort(T,axis=1)
    schreier = np.unique(np.vstack([
        np.take_along_axis(invT[edges[:,j]],g[T],axis=1)
        for j,g in enumerate(gens)]),axis=0)
    rng = np.random.default_rng(413)
    H = PermutationGroup([Permutation(list(range(m)))])
    chosen = []
    target = factorial(m)//(2*n)
    for ix in rng.permutation(len(schreier)):
        g = schreier[ix]
        s = Permutation(g.tolist())
        if not H.contains(s):
            H = PermutationGroup([*H.generators,s])
            chosen.append(image(g))
            if H.order() == target:
                break
    assert H.order() == target
    color = np.full(n,-1,dtype=np.int32)
    seeds,sizes = [],[]
    for h in range(n):
        if color[h] >= 0:
            continue
        j = len(seeds)
        seeds.append(h)
        orb = [h]
        color[h] = j
        for v in orb:
            for g in chosen:
                z = g[v]
                if color[z] < 0:
                    color[z] = j
                    orb.append(z)
        sizes.append(len(orb))
    r = len(seeds)
    if r < 6:
        return n,r,None,None,None
    Q = np.empty((r,r,r),dtype=np.int32)
    for h,v in enumerate(seeds):
        dest = image(T[v])
        assert dest[0] == v
        Q[:,h,:] = np.bincount(color*r+color[dest],minlength=r*r).reshape(r,r)
    return n,r,Q,np.array(sizes),[tuple(map(int,V[v])) for v in seeds]

def layers(M):
    seen = np.zeros(len(M),dtype=bool)
    front = np.array([0])
    L = []
    while len(front):
        seen[front] = True
        L.append(front)
        front = np.flatnonzero(M[front].any(axis=0) & ~seen)
    return L,seen.all()

def array(M,L):
    B,C = [],[]
    for i,row in enumerate(L):
        for j,acc in ((i-1,C),(i+1,B)):
            if 0 <= j < len(L):
                v = M[np.ix_(row,L[j])].sum(axis=1)
                if np.any(v != v[0]):
                    return None
                acc.append(int(v[0]))
    return tuple(B),tuple(C)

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
    assert len(iso) == d+1 and iso[-1][0] == (k,k)
    lo,hi = iso[-2][0]
    u = [one,X.mul_ground(sp.Rational(1,k))]
    for j in range(1,d):
        u.append(((X-a[j])*u[j]-c[j]*u[j-1]).mul_ground(sp.Rational(1,b[j])))
    def sign(q):
        if lo == hi:
            return int(sp.sign(q.eval(lo)))
        if q.is_zero or P.gcd(q).count_roots(lo,hi):
            return 0
        l,h = lo,hi
        while q.count_roots(l,h):
            l,h = P.refine_root(l,h,steps=4)
        return int(sp.sign(q.eval((l+h)/2)))
    tests = [(i,tuple(sign(i*i*(one-u[e])-e*e*(one-u[i])) for e in (d-1,d)))
             for i in range(d//2+1,d-1)]
    if lo == hi:
        scores = tuple(i*i*(1-u[1].eval(lo))/(1-u[i].eval(lo))
                       for i in range(d//2+1,d+1))
        return ("theta",lo,"eligible R",scores,"signs",tests)
    return ("charpoly",P.as_expr(),"theta interval",(lo,hi),"signs",tests)

certs = {}
total = Counter()
def screen(name,m,blocks):
    n,r,Q,sizes,reps = action(m,blocks)
    if Q is None:
        print(name,"degree",n,"rank",r,"excluded by rank",flush=True)
        return
    assert np.all((Q[:,:,0] != 0).sum(axis=1) == 1)
    rev = Q[:,:,0].argmax(axis=1)
    assert np.array_equal(rev[rev],np.arange(r))
    live,good = [],[]
    hist,multi = Counter(),Counter()
    for j in range(1,r):
        t = int(rev[j])
        if t < j:
            continue
        M = Q[j] if j == t else Q[j]+Q[t]
        assert np.array_equal(sizes[:,None]*M,(sizes[:,None]*M).T)
        L,connected = layers(M)
        if not connected:
            print(name,n,r,"imprimitive: disconnected symmetrized orbital",j,flush=True)
            return
        d = len(L)-1
        hist[d] += 1
        if d >= 5:
            rel = tuple(sorted({j,t}))
            live.append((rel,M))
            arr = array(M,L)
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
                arr = array(both,L)
                if arr:
                    good.append((names+(rel,),arr))
                extend(z+1,both,names+(rel,))
    for z,(rel,M) in enumerate(live):
        extend(z+1,M,(rel,))
    total.update(actions=1,singles=sum(hist.values()),multi_visited=sum(multi.values()),
                 unions_covered=(1<<sum(hist.values()))-1,
                 diameter_at_least_five=sum(v for h,v in (hist+multi).items() if h>=5),
                 DR=len(good))
    print(name,"degree,rank",n,r,"single d",dict(sorted(hist.items())),
          "multi d visited",dict(sorted(multi.items())),"DR",len(good),flush=True)
    for rels,arr in good:
        if arr not in certs:
            certs[arr] = certificate(arr)
        # One-based positions are not used: bit j labels natural point j.
        print("  orbital reps (block masks)",
              tuple(tuple(reps[j] for j in rel) for rel in rels),
              "array",arr,certs[arr],flush=True)

for m in range(11,16):
    for k in range(5,(m-1)//2+1):
        if 257 <= comb(m,k) <= 4095:
            screen(f"A{m} on {k}-sets",m,[mask(range(k))])
for m in range(4,17):
    for a in range(2,m):
        b = m//a
        if m != a*b or b < 2:
            continue
        n = factorial(m)//(factorial(a)**b*factorial(b))
        if 257 <= n <= 4095:
            blocks = [mask(range(i*a,(i+1)*a)) for i in range(b)]
            screen(f"A{m} on partitions {a}^{b}",m,blocks)

lines = {mask(3*x+y for x,y in product(range(3),repeat=2) if (a*x+b*y)%3 == t)
         for a,b in [(0,1),(1,0),(1,1),(1,2)] for t in range(3)}
screen("A9 on copies of AG(2,3)",9,lines)
sqs = {L | (1<<9) for L in lines}
for a,b in product(range(3),repeat=2):
    for t in (1,2):
        sqs.add(mask(3*x+y for x,y in product(range(3),repeat=2)
                     if ((x-a)**2+(y-b)**2)%3 == t))
designs = [(10,3,4,sqs)]
x = sp.Symbol("x")
f = next(f for f,e in sp.factor_list(sp.Poly(x**11-1,x,modulus=3))[1] if f.degree()==5)
g = np.array([int(f.nth(j))%3 for j in range(6)])
G = np.zeros((6,11),dtype=np.int32)
for i in range(6):
    G[i,i:i+6] = g
W = np.array(list(product(range(3),repeat=6))) @ G % 3
for m,t,k in ((11,4,5),(12,5,6)):
    U = W if m == 11 else np.column_stack((W,(-W.sum(axis=1))%3))
    blocks = {mask(np.flatnonzero(w)) for w in U if np.count_nonzero(w)==k}
    designs.append((m,t,k,blocks))
for m,t,k,blocks in designs:
    counts = Counter(mask(s) for B in blocks
                     for s in combinations([i for i in range(m) if B>>i&1],t))
    assert len(counts)==comb(m,t) and set(counts.values())=={1}
    screen(f"A{m} on copies of S({t},{k},{m})",m,blocks)
print("totals",dict(total),"distinct DR arrays",len(certs),flush=True)
```
