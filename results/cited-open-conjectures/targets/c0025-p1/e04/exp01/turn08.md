```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from math import factorial, lcm, prod
import numpy as np

# Rebuild Omega_8^+(2) from the even-weight subspace of F2^9,
# Q(v) = wt(v)/2 mod 2. Its A9 subgroup gives a small transversal
# for exact centralizer and conjugacy computations.
S = 174182400
target = Fraction(89, 325)
rng = np.random.default_rng(22408)
E = np.arange(256, dtype=np.uint8)
lift = [v | ((v.bit_count() % 2) << 8) for v in range(256)]
Q = np.array([(v.bit_count()//2) % 2 for v in lift])
B = np.array([[(v&w).bit_count() % 2 for w in lift] for v in lift], dtype=np.uint8)
d = np.array([255 ^ ((1<<i) & 255) for i in range(9)], dtype=np.uint8)
bits = np.array([1<<i for i in range(8)] + [0], dtype=np.uint8)

def linear(cols):
    t = np.zeros(256, dtype=np.uint8)
    for i,c in enumerate(cols):
        k = 1<<i
        t[k:2*k] = t[:k] ^ c
    return t

def coordinate(p):
    t = np.zeros((len(p),256), dtype=np.uint8)
    for i in range(8):
        k = 1<<i
        t[:,k:2*k] = t[:,:k] ^ (bits[p[:,i]] ^ bits[p[:,8]])[:,None]
    return t

p = np.array(list(permutations(range(9))), dtype=np.uint8)
odd = np.zeros(len(p),dtype=bool)
for i in range(9):
    for j in range(i):
        odd ^= p[:,j] > p[:,i]
p = p[~odd]
assert len(p) == 181440
hi = coordinate(np.argsort(p,axis=1).astype(np.uint8))
hr = np.arange(len(p))
gens = []
for i in range(7):
    a = np.arange(9,dtype=np.uint8)
    a[i:i+3] = [i+1,i+2,i]
    gens.append(coordinate(a[None])[0])
def symmetry(v):
    assert Q[v] == 1
    return E ^ (B[v]*v)
outside = symmetry(63)
gens.append(outside[symmetry(3)])

def orbit(seed, degree, trans=False):
    first = np.sort(np.array(seed,dtype=np.uint8))
    dom, seen = [first], {first.tobytes()}
    tr = [E] if trans else None
    for i,x in enumerate(dom):
        for g in gens:
            y = np.sort(g[x])
            k = y.tobytes()
            if k not in seen:
                seen.add(k)
                dom.append(y)
                if trans:
                    tr.append(g[tr[i]])
        assert len(dom) <= degree
    assert len(dom) == degree
    return (np.stack(dom),np.stack(tr)) if trans else np.stack(dom)

simplexes,T = orbit(d,960,True)
Ti = np.argsort(T,axis=1).astype(np.uint8)
assert len(T)*len(p) == S
print("Certified group order from A9 simplex orbit:",len(T),len(p),S,flush=True)

sing = E[(Q==0)&(E!=0)]
nonsing = E[Q==1]
assert (len(sing),len(nonsing)) == (135,120)
def hyperbolic_basis():
    pairs = []
    perp = list(map(int,E[1:]))
    for _ in range(4):
        u = next(v for v in perp if Q[v]==0)
        w = next(v for v in perp if Q[v]==0 and B[u,v])
        pairs.append((u,w))
        perp = [v for v in perp if not B[v,u] and not B[v,w]]
    return [u for u,w in pairs]+[w for u,w in pairs]
basis = hyperbolic_basis()
fromh = linear(basis)
toh = np.argsort(fromh).astype(np.uint8)
lag = fromh[1:16]
ruling0 = orbit(lag,135)
ruling1 = orbit(outside[lag],135)
assert not ({a.tobytes() for a in ruling0} & {a.tobytes() for a in ruling1})
null2 = set()
ell2 = set()
for i in range(1,256):
    for j in range(i+1,256):
        k = i^j
        if j<k and Q[i]==Q[j]==Q[k]:
            (ell2 if Q[i] else null2).add((i,j,k))
assert (len(null2),len(ell2)) == (1575,1120)
domains = [
    ("singular vector",sing[:,None]), ("nonsingular vector",nonsing[:,None]),
    ("first ruling",ruling0), ("second ruling",ruling1), ("A9 simplex",simplexes),
    ("totally singular 2-space",np.array(sorted(null2),dtype=np.uint8)),
    ("anisotropic 2-space",np.array(sorted(ell2),dtype=np.uint8))]
vecrows = [[],[]]
missing = [Counter() for _ in domains]
burnside = [0]*len(domains)
classes = []
buckets = defaultdict(list)
samples = []
covered = 0

def signature(x):
    used = bytearray(256)
    counts = Counter()
    for i in range(1,256):
        if not used[i]:
            j,k = i,0
            while not used[j]:
                used[j] = 1
                j,k = int(x[j]),k+1
            counts[int(Q[i]),k] += 1
    return tuple(sorted(counts.items()))

def pack(a):
    return np.ascontiguousarray(a).view("<u8").ravel()
def positions(keys,query):
    idx = np.searchsorted(keys,query)
    keep = (idx<len(keys)) & (keys[np.minimum(idx,len(keys)-1)]==query)
    return np.flatnonzero(keep),idx[keep]

def fuse(x):
    global covered
    signature_x = signature(x)
    ty = pack(Ti[np.arange(960)[:,None], x[T[:,d[:8]]]])
    for z in buckets[signature_x]:
        if len(positions(classes[z][2],ty)[0]):
            return z

    # Compare h^-1 x h for all h in A9 with t^-1 x t for every
    # transversal element. Each agreement gives one G-centralizer element.
    arr = np.empty((len(p),8),dtype=np.uint8)
    for j in range(8):
        arr[:,j] = hi[hr,x[d[p[:,j]]]]
    keys = pack(arr)
    unique, first, mult = np.unique(keys,return_index=True,return_counts=True)
    assert np.all(mult == mult[0])
    which,loc = positions(unique,ty)
    ch = int(mult[0])
    cg = len(which)*ch
    m = lcm(*(k for (_,k),num in signature_x))
    assert S%cg==0 and cg%m==0
    z = len(classes)
    classes.append((m,cg,unique))
    buckets[signature_x].append(z)
    sz = S//cg
    covered += sz
    assert covered<=S

    for j,(_,dom) in enumerate(domains):
        fixed = int(np.count_nonzero(np.all(np.sort(x[dom],axis=1)==dom,axis=1)))
        burnside[j] += fixed*sz
        if not fixed:
            missing[j][m,cg] += 1
    if m==1:
        assert cg==S
        for j in (0,1):
            vecrows[j].append((1,S//len(domains[j][1])))
        return z

    key_x = int.from_bytes(x[d[:8]].tobytes(),"little")
    inside = hi[keys==key_x]
    reps = np.take_along_axis(T[which],hi[first[loc]],axis=1)
    assert len(inside)==ch
    Cgens = np.concatenate((inside,reps))
    assert np.all(Cgens[:,x] == x[Cgens])
    # Each centralizer orbit on fixed vectors represents one H-class.
    for j,V in enumerate((sing,nonsing)):
        rest = set(map(int,V[x[V]==V]))
        while rest:
            v = min(rest)
            orb,seen = [v],{v}
            for w in orb:
                for u0 in np.unique(Cgens[:,w]):
                    u = int(u0)
                    if u not in seen:
                        seen.add(u)
                        orb.append(u)
            assert seen<=rest and cg%len(orb)==0
            rest -= seen
            vecrows[j].append((m,cg//len(orb)))
    if m in (2,3,4,5,7,9):
        for _ in range(80):
            y = reps[rng.integers(len(reps))][inside[rng.integers(ch)]]
            samples.append(x[y])
    return z

fuse(E)
# Every A9-class, including both halves of each split cycle type.
def partitions(n,lo=1):
    if n==0:
        yield ()
    for i in range(lo,n+1):
        for tail in partitions(n-i,i):
            yield (i,)+tail
a9rows = []
tau = np.array([1,0,2,3,4,5,6,7,8],dtype=np.uint8)
for part in partitions(9):
    if (9-len(part))%2:
        continue
    a = np.arange(9,dtype=np.uint8)
    u = 0
    for k in part:
        a[u:u+k] = np.roll(a[u:u+k],-1)
        u += k
    s = 2 if all(k%2 and v==1 for k,v in Counter(part).items()) else 1
    c = prod(k**v*factorial(v) for k,v in Counter(part).items())*s//2
    a9rows.extend([(lcm(*part),c)]*s)
    fuse(coordinate(a[None])[0])
    if s==2:
        fuse(coordinate(tau[a[tau]][None])[0])

# Enumerate a Sylow 2-subgroup in hyperbolic coordinates and take
# representatives up to its own conjugacy to find the rare unipotent classes.
ug = []
for i in range(1,4):
    a = [1<<j for j in range(8)]
    a[i] ^= 1<<(i-1)
    a[4+i-1] ^= 1<<(4+i)
    ug.append(fromh[linear(a)[toh]])
for i in range(4):
    for j in range(i):
        a = [1<<k for k in range(8)]
        a[4+i] ^= 1<<j
        a[4+j] ^= 1<<i
        ug.append(fromh[linear(a)[toh]])
pool,ids = [E],{E.tobytes():0}
for x in pool:
    for g in ug:
        y = g[x]
        k = y.tobytes()
        if k not in ids:
            ids[k] = len(pool)
            pool.append(y)
assert len(pool)==4096 and all(np.array_equal(g[g],E) for g in ug)
unseen = set(range(len(pool)))
while unseen:
    j = min(unseen)
    fuse(pool[j])
    cl = [j]
    unseen.remove(j)
    for i in cl:
        for g in ug:
            k = ids[g[pool[i][g]].tobytes()]
            if k in unseen:
                unseen.remove(k)
                cl.append(k)
print("After A9 and Sylow 2: classes",len(classes),"elements accounted for",covered,flush=True)

for x in samples:
    if covered==S:
        break
    fuse(x)
trials = 0
while covered<S and trials<12000:
    x = T[rng.integers(len(T))][hi[rng.integers(len(hi))]]
    fuse(x)
    trials += 1
print("Ambient classes",len(classes),"covered",covered,"of",S,"random draws",trials,flush=True)
assert covered==S and all(v==S for v in burnside)
grows = [(m,c) for m,c,_ in classes]
def matching(hrows):
    edges = [[j for j,(mh,ch) in enumerate(hrows) if m==mh and c%ch==0]
             for m,c in grows]
    owner = {}
    def augment(i,seen):
        for j in edges[i]:
            if j not in seen:
                seen.add(j)
                if j not in owner or augment(owner[j],seen):
                    owner[j] = i
                    return True
        return False
    return sum((Fraction(1,grows[i][1]) for i in
                sorted(range(len(grows)),key=lambda i:grows[i][1])
                if not augment(i,set())),Fraction())

for j,(label,dom) in enumerate(domains):
    absent = missing[j]
    exact = sum((Fraction(k,c) for (m,c),k in absent.items()),Fraction())
    hrows = {0:vecrows[0],1:vecrows[1],4:a9rows}.get(j)
    lo = None
    if hrows is not None:
        hs = S//len(dom)
        assert all(hs%c==0 for _,c in hrows) and sum(hs//c for _,c in hrows)==hs
        lo = matching(hrows)
        assert lo<=exact
    print(label,"index",len(dom),"matching",lo,"exact",exact,"D",exact*S,
          "gap",exact-target,"VIOLATION" if exact<target else "excluded")
    print("  missing (order,centralizer,multiplicity):",
          sorted((*key,val) for key,val in absent.items()))
```
