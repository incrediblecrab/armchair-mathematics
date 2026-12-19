```python
from itertools import combinations
from collections import Counter, defaultdict
from functools import lru_cache
from math import gcd
import numpy as np

P = [(t,int(j==1),int(j==2),int(j==3))
     for j,l in enumerate((3,3,2,2)) for t in range(l)]
L = np.array(P,dtype=np.int64)
dif = {tuple(x-y for x,y in zip(p,q)) for p in P for q in P}
rows = {min(tuple(x-y for x,y in zip(p,q)),tuple(y-x for x,y in zip(p,q)))
        for p,q in combinations(dif,2)}
R = np.array(sorted(rows),dtype=np.int64)
def primitive(X):
    g = np.gcd.reduce(np.abs(X),axis=1)
    X = X[g!=0]//g[g!=0,None]
    X *= np.sign(X[np.arange(len(X)),(X!=0).argmax(axis=1)])[:,None]
    return np.unique(X,axis=0)
U = primitive(R)
ijk = np.array(list(combinations(range(len(U)),3)),dtype=np.int32)
a,b,c = (U[ijk[:,j]] for j in range(3))
def det3(i,j,k):
    return (a[:,i]*(b[:,j]*c[:,k]-b[:,k]*c[:,j]) -
            a[:,j]*(b[:,i]*c[:,k]-b[:,k]*c[:,i]) +
            a[:,k]*(b[:,i]*c[:,j]-b[:,j]*c[:,i]))
N = primitive(np.column_stack([(-1)**i*det3(*(j for j in range(4) if j!=i))
                               for i in range(4)]))
S = [1]
for m in range(1,1024):
    b = m&-m
    z = S[m^b]
    S.append(z|(z<<b))

def relaxation(coords):
    f = Counter(coords)
    one = two = three = 0
    for h in {x-y for x in f for y in f}:
        mult = [f.get(x-h,0) for x in coords]
        for j in range(1,max(mult)+1):
            t = S[sum(1<<i for i,k in enumerate(mult) if k>=j)]
            three |= two&t
            two |= one&t
            one |= t
    return three.bit_count()

def complement(u):
    # Integral change of coordinates with first column the primitive tangent.
    x = list(map(int,u))
    Z = np.eye(4,dtype=np.int64)
    for i in (1,2,3):
        while x[i]:
            k = x[0]//x[i]
            x[0],x[i] = x[i],x[0]-k*x[i]
            Z[:,i] += k*Z[:,0]
            Z[:,[0,i]] = Z[:,[i,0]]
    assert abs(x[0])==1
    assert np.array_equal(Z[:,0]*x[0],u)
    return Z[:,1:]

@lru_cache(maxsize=50000)
def subgroup(d,gs):
    k = len(gs[0])
    zero = (0,)*k
    el = {zero}
    for v in gs:
        if v in el:
            continue
        old = tuple(el)
        t = v
        while t not in el:
            el.update(tuple((a+b)%d for a,b in zip(w,t)) for w in old)
            t = tuple((a+b)%d for a,b in zip(t,v))
    assert len(el)==d
    return tuple((d//g,tuple(a//g for a in v))
                 for v in el for g in [gcd(d,*v)])

def origins(A):
    # For every transversal basis T enumerate T^{-1} Z^r / Z^r.
    # This includes every possible cyclic restriction to the saturated row span.
    k = A.shape[1]
    ix = np.array(list(combinations(range(len(A)),k)),dtype=np.int32)
    a,b = A[ix[:,0]],A[ix[:,1]]
    if k==3:
        c = A[ix[:,2]]
        bc,ca,ab = np.cross(b,c),np.cross(c,a),np.cross(a,b)
        det = (a*bc).sum(axis=1)
        gen = np.stack((bc,ca,ab),axis=1)
    else:
        det = a[:,0]*b[:,1]-a[:,1]*b[:,0]
        gen = np.stack((np.column_stack((b[:,1],-b[:,0])),
                        np.column_stack((-a[:,1],a[:,0]))),axis=1)
    ans = {(1,(0,)*k)}
    for d in np.unique(np.abs(det)):
        d = int(d)
        if d<=1:
            continue
        G = gen[np.abs(det)==d]%d
        base = np.array([d**i for i in range(k)],dtype=np.int64)
        enc = np.minimum(G@base,((-G)%d)@base)
        enc.sort(axis=1)
        for row in np.unique(enc,axis=0).tolist():
            gs = tuple(tuple((v//d**i)%d for i in range(k)) for v in row)
            ans.update(subgroup(d,gs))
    return sorted(ans)

def profile(xs,ys,q):
    pts = list(zip(xs,ys))
    if len(set(pts))!=10:
        return None
    diff = [(x-u,(y-v)%q) for x,y in pts for u,v in pts]
    masks = defaultdict(int)
    for j,h in enumerate(diff):
        masks[h] |= 1<<(j//10)
    stab = [v for (u,v),m in masks.items() if m==1023 and u==0]
    mod = gcd(q,*stab)
    assert len(stab)==q//mod
    M = {(h,v%mod):m for (h,v),m in masks.items()}
    assert len(M)*len(stab)==len(masks)
    one = two = three = 0
    for s,m in M.items():
        if s==(0,0):
            continue
        t = S[m]
        three |= two&t
        two |= one&t
        one |= t
    E = two.bit_count()
    if 3*E<=1024:
        return E,0,0
    ex = two&~three
    pair = {h:(two&S[m]).bit_count() for h,m in M.items()}
    high = nt = 0
    for (h,m),(k,f) in combinations(((h,m) for h,m in M.items() if h!=(0,0)),2):
        I = m&f
        if not I or not (ex>>I&1):
            continue
        nt += 1
        high = max(high,3*E-pair[h]-pair[k]-pair[k[0]-h[0],(k[1]-h[1])%mod]
                   +(1<<I.bit_count()))
    return E,nt,high

def process(flats,rank):
    stats = Counter()
    highs = Counter()
    worst = None
    over = []
    for u,Z in flats:
        u = np.asarray(u,dtype=np.int64)
        xs = (L@u).tolist()
        A = R[(R@u)==0]@Z
        points = origins(A)
        stats["flats"] += 1
        stats["torsion origins"] += len(points)
        sigs = set()
        for q,z in points:
            z = np.array(z,dtype=np.int64)
            sig = np.packbits((A@z)%q==0).tobytes()
            if sig in sigs:
                continue
            sigs.add(sig)
            y = Z@z
            res = profile(xs,((L@y)%q).tolist(),q)
            if res is None:
                continue
            E,t,h = res
            stats["collision-free signatures"] += 1
            if E>=342:
                stats["survive 3E"] += 1
                stats["oriented rooted triples"] += t
                highs[h] += 1
                record = (h,E,tuple(map(int,u)),q,tuple(map(int,y%q)))
                if worst is None or record>worst:
                    worst = record
                if h>1024:
                    over.append(record)
        stats["all signatures"] += len(sigs)
    print("rank",rank,dict(stats),"pool-cap histogram among survivors",sorted(highs.items()),
          "worst (pool,E,tangent,q,offsets)",worst,"oversized",len(over),flush=True)
    for r in sorted(over,reverse=True)[:12]:
        print("oversized example",r)

# Sole surviving rank-two flat from the previous test: step=0, start2=start3
# on the tangent. 100 is generic for all formal pair-difference comparisons.
process([((0,100,1,1),np.eye(4,dtype=np.int64)[:,[0,2]])],2)
good = [u for u,xs in zip(N,(N@L.T).tolist()) if relaxation(xs)>=342]
assert len(good)==876
process(((u,complement(u)) for u in good),3)
```
