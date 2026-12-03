```python
from collections import Counter
from itertools import combinations
from math import comb
import numpy as np
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup

# Construct M24 from its Witt design, then take point stabilizers M23 and M22.
x = sp.Symbol("x")
f = next(f for f,e in sp.factor_list(sp.Poly(x**23-1,x,modulus=2))[1]
         if f.degree() == 11)
g = sum((int(f.nth(j)) % 2) << j for j in range(12))
words = [0]
for j in range(12):
    words += [w ^ (g << j) for w in words]
words = [w | ((w.bit_count() % 2) << 23) for w in words]
octads = sorted(w for w in words if w.bit_count() == 8)
dodecads = sorted(w for w in words if w.bit_count() == 12)
assert len(octads) == 759 and len(dodecads) == 2576
O = np.array(octads,dtype=np.int32)
inc = ((O[:,None] >> np.arange(24)) & 1).astype(np.int32)
sigs = [np.sort(O & ((1 << j)-1)) for j in range(25)]
def automorphisms(prefix, used, codes):
    j = len(prefix)
    if j == 24:
        yield prefix
        return
    for t in range(24):
        if not (used >> t & 1):
            nxt = codes + (inc[:,t] << j)
            if np.array_equal(np.sort(nxt), sigs[j+1]):
                yield from automorphisms(prefix+[t],used | (1 << t),nxt)

shift = [(i+1)%23 for i in range(23)] + [23]
invert = [23] + [-pow(i,-1,23)%23 for i in range(1,23)] + [0]
def apply_mask(w,p):
    return sum(1 << p[i] for i in range(24) if w >> i & 1)
assert all({apply_mask(w,p) for w in octads} == set(octads) for p in (shift,invert))
G = PermutationGroup([Permutation(shift),Permutation(invert)])
assert G.order() == 6072
for t in automorphisms(list(range(5)),31,O & 31):
    s = Permutation(t)
    if not G.contains(s):
        G = PermutationGroup([*G.generators,s])
        if G.order() == 244823040:
            break
assert G.order() == 244823040
def small_generators(G):
    H = PermutationGroup([Permutation(list(range(24)))])
    chosen = []
    for s in G.generators:
        if not H.contains(s):
            chosen.append(s)
            H = PermutationGroup(chosen)
            if H.order() == G.order():
                break
    assert H.order() == G.order()
    return H
M24 = small_generators(G)
M23 = small_generators(M24.stabilizer(23))
M22 = small_generators(M23.stabilizer(22))
assert (M23.order(),M22.order()) == (10200960,443520)
print("Witt group orders verified; binary generator mask",g,flush=True)

full = (1 << 24)-1
trios = set()
Oset = set(octads)
for j,a in enumerate(octads):
    for b in octads[j+1:]:
        if not a & b:
            c = full ^ a ^ b
            assert c in Oset
            trios.add(tuple(sorted((a,b,c))))
sextets = set()
def mask(s):
    return sum(1 << i for i in s)
for s in combinations(range(24),4):
    a = mask(s)
    rem = O[(O & a) == a] ^ a
    blocks = tuple(sorted([a,*map(int,rem)]))
    assert len(blocks) == 6 and sum(blocks) == full
    sextets.add(blocks)
assert len(sextets) == 1771 and len(trios) == 3795
structures = {
    "octads":[(a,) for a in octads],
    "dodecads":[(a,) for a in dodecads],
    "complementary dodecad pairs":[(a,full^a) for a in dodecads if a < (full^a)],
    "sextets":sorted(sextets),
    "trios":sorted(trios),
}

def tab(p):
    t = np.zeros(4096,dtype=np.int32)
    for i,j in enumerate(p):
        t[1<<i:2<<i] = t[:1<<i] | (1 << int(j))
    return t

def action_image(p,V,index):
    w = tab(p[:12])[V & 4095] | tab(p[12:])[V >> 12]
    w.sort(axis=1)
    return np.fromiter((index[v.tobytes()] for v in w),dtype=np.int32,count=len(V))

def orbit(gens,seed,seen):
    pts = [seed]
    seen[seed] = True
    for v in pts:
        for p in gens:
            z = p[v]
            if not seen[z]:
                pts.append(int(z))
                seen[z] = True
    return pts

def quotient(order,gens,V,edges):
    n = len(V)
    T = np.empty((n,24),dtype=np.int8)
    T[0] = np.arange(24)
    seen = {0}
    queue = [0]
    for v in queue:
        for p,e in zip(gens,edges):
            z = int(e[v])
            if z not in seen:
                T[z] = p[T[v]]
                seen.add(z)
                queue.append(z)
    assert len(queue) == n
    index = {v.tobytes():j for j,v in enumerate(V)}
    inv = np.argsort(T,axis=1)
    schreier = np.unique(np.vstack([
        np.take_along_axis(inv[e],p[T],axis=1) for p,e in zip(gens,edges)
    ]),axis=0)
    H = PermutationGroup([Permutation(list(range(24)))])
    chosen = []
    for ix in np.random.default_rng(59).permutation(len(schreier)):
        t = schreier[ix]
        s = Permutation(t.tolist())
        if not H.contains(s):
            H = PermutationGroup([*H.generators,s])
            chosen.append(action_image(t,V,index))
            if H.order()*n == order:
                break
    assert H.order()*n == order
    seen = np.zeros(n,dtype=bool)
    seeds,sizes = [],[]
    color = np.empty(n,dtype=np.int32)
    for v in range(n):
        if not seen[v]:
            pts = orbit(chosen,v,seen)
            color[pts] = len(seeds)
            seeds.append(v)
            sizes.append(len(pts))
    r = len(seeds)
    if r < 6:
        return r,None,None,None
    Q = np.empty((r,r,r),dtype=np.int32)
    for h,v in enumerate(seeds):
        dest = action_image(T[v],V,index)
        assert dest[0] == v
        Q[:,h,:] = np.bincount(r*color+color[dest],minlength=r*r).reshape(r,r)
    return r,Q,np.array(sizes),[tuple(map(int,V[v])) for v in seeds]

def layers(M):
    seen = np.zeros(len(M),dtype=bool)
    front = np.array([0])
    L = []
    while len(front):
        seen[front] = True
        L.append(front)
        front = np.flatnonzero(M[front].any(axis=0) & ~seen)
    return L,bool(seen.all())

def array(M,L):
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
    if lo==hi:
        return lo,tuple(i*i*(1-u[1].eval(lo))/(1-u[i].eval(lo))
                        for i in range(d//2+1,d+1)),tests
    return P.as_expr(),(lo,hi),tests

tot = Counter()
certs = {}
def screen(label,V,r,Q,sizes,reps):
    assert np.all((Q[:,:,0] != 0).sum(axis=1) == 1)
    rev = Q[:,:,0].argmax(axis=1)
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
            tot["imprimitive_rank6+"] += 1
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
    tot.update(actions=1,singles=sum(hist.values()),multi_visited=sum(multi.values()),
               unions_covered=(1<<sum(hist.values()))-1,
               diameter_ge5=sum(v for h,v in (hist+multi).items() if h>=5),DR=len(good))
    print(label,"base",tuple(map(int,V[0])),"degree,rank",len(V),r,
          "single diam",dict(sorted(hist.items())),"multi diam",dict(sorted(multi.items())),
          "DR",len(good),flush=True)
    for rels,arr in good:
        if arr not in certs:
            certs[arr] = certificate(arr)
        print("  orbital reps",tuple(tuple(reps[j] for j in rel) for rel in rels),
              "array",arr,"certificate",certs[arr],flush=True)

for m,group in ((24,M24),(23,M23),(22,M22)):
    perms = [np.array(s.array_form,dtype=np.int8) for s in group.generators]
    inputs = dict(structures)
    for k in (3,4,5):
        inputs[f"{k}-sets"] = [(mask(s),) for s in combinations(range(m),k)]
    for name,objects in inputs.items():
        V = np.array(objects,dtype=np.int32)
        index = {v.tobytes():j for j,v in enumerate(V)}
        edges = [action_image(p,V,index) for p in perms]
        seen = np.zeros(len(V),dtype=bool)
        for v in range(len(V)):
            if seen[v]:
                continue
            pts = orbit(edges,v,seen)
            if not 257 <= len(pts) <= 4095:
                continue
            tot["degree_in_window"] += 1
            loc = np.full(len(V),-1,dtype=np.int32)
            loc[pts] = np.arange(len(pts))
            W = V[pts]
            r,Q,sizes,reps = quotient(group.order(),perms,W,[loc[e[pts]] for e in edges])
            if r < 6:
                tot["rank_below_6"] += 1
            else:
                screen(f"M{m} {name}",W,r,Q,sizes,reps)
    print("through M"+str(m),dict(tot),flush=True)
print("distinct DR arrays",len(certs),flush=True)
```
