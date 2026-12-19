```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd, lcm
import random
import numpy as np

# Reconstruct the ambient class table and six coset characters of G2(3).
# Use the automorphisms of the split octonion algebra over F3, not candidate fusions.
rng = random.Random(22405)
S = 3**6 * (3**6-1) * (3**2-1)
target = Fraction(89,325)
fano = [(0,1,2),(0,3,4),(0,6,5),(1,3,5),(1,4,6),(2,3,6),(2,5,4)]
def cross(u,v):
    z = np.zeros(7,dtype=int)
    for i,j,k in fano:
        for a,b,c in ((i,j,k),(j,k,i),(k,i,j)):
            z[c] += u[a]*v[b]-u[b]*v[a]
    return z%3

V = np.array(list(product(range(3),repeat=7)),dtype=int)
norm = np.sum(V*V,axis=1)%3
U = V[norm==1]
def choose(A):
    return A[rng.randrange(len(A))]
def generator():
    u = choose(U)
    v = choose(U[(U@u)%3==0])
    uv = cross(u,v)
    w = choose(U[np.all((U@np.stack([u,v,uv]).T)%3==0,axis=1)])
    A = np.stack([u,v,uv,w,cross(u,w),cross(v,w),cross(uv,w)],axis=1)
    assert np.array_equal((A.T@A)%3,np.eye(7,dtype=int))
    assert all(np.array_equal(cross(A[:,i],A[:,j]),A[:,k]) for i,j,k in fano)
    return A

def canonical(x):
    return tuple(int(t) for t in (x*next(a for a in x if a))%3)
vectors = sorted({canonical(v) for v in V if v.any()},
                 key=lambda v:((1,0,2).index(sum(a*a for a in v)%3),v))
L = np.array(vectors)
lookup = {v:i for i,v in enumerate(vectors)}
def lineid(v):
    return lookup[canonical(v)]
D = len(L)
E = np.arange(D,dtype=np.uint16)
gens = [np.array([lineid(v) for v in (L@generator().T)%3],dtype=np.uint16)
        for _ in range(5)]
lengths = np.sum(L*L,axis=1)%3
n = int(np.count_nonzero(lengths==1))
assert set(lengths[:n])=={1} and D==1093

def orbit(seed):
    seed = tuple(sorted(seed))
    dom, numbers = [seed], {seed:0}
    maps = [[] for _ in gens]
    for obj in dom:
        for k,g in enumerate(gens):
            y = tuple(sorted(int(g[i]) for i in obj))
            if y not in numbers:
                numbers[y] = len(dom)
                dom.append(y)
            maps[k].append(numbers[y])
    return np.array(dom,dtype=np.uint16), [np.array(m) for m in maps]

def subgroup_data(acts):
    degree = len(acts[0])
    assert S%degree==0
    size = S//degree
    T = np.empty((degree,D),dtype=np.uint16)
    T[0] = E
    seen = {0}
    queue = [0]
    for i in queue:
        for g,act in zip(gens,acts):
            j = int(act[i])
            if j not in seen:
                seen.add(j)
                queue.append(j)
                T[j] = g[T[i]]
    assert len(queue)==degree
    Ti = np.argsort(T,axis=1).astype(np.uint16)
    H, elements, num = [], [E], {E.tobytes():0}
    for _ in range(300):
        if len(elements)==size:
            break
        k,i = rng.randrange(len(gens)),rng.randrange(degree)
        h = Ti[acts[k][i]][gens[k][T[i]]]
        if h.tobytes() in num:
            continue
        H.append(h)
        elements,num = [E],{E.tobytes():0}
        for x in elements:
            for a in H:
                y = a[x]
                b = y.tobytes()
                if b not in num:
                    num[b] = len(elements)
                    elements.append(y)
            assert len(elements)<=size
    assert len(elements)==size, (degree,len(elements),size)
    inv = [np.argsort(a).astype(np.uint16) for a in H]
    remaining = set(range(size))
    reps = []
    while remaining:
        j = next(iter(remaining))
        remaining.remove(j)
        cl = [j]
        for i in cl:
            for a,ai in zip(H,inv):
                k = num[a[elements[i][ai]].tobytes()]
                if k in remaining:
                    remaining.remove(k)
                    cl.append(k)
        assert size%len(cl)==0
        reps.append((elements[j],size//len(cl)))
    return T,Ti,np.stack(elements),reps

primary = [g[:n] for g in gens]
T,Ti,P,reps = subgroup_data(primary)
print("G2(3): orbit and stabilizer certify order",n,len(P),n*len(P),flush=True)

base = [0]
remaining = np.arange(len(P))
while len(remaining)>1:
    pt = min(rng.sample(range(1,n),32),key=lambda j:np.count_nonzero(P[remaining,j]==j))
    if np.all(P[remaining,pt]==pt):
        pt = int(np.flatnonzero(P[remaining[1],:n]!=E[:n])[0])
    base.append(pt)
    remaining = remaining[P[remaining,pt]==pt]
subdegrees = np.zeros(n,dtype=int)
for i in range(n):
    if not subdegrees[i]:
        o = np.unique(P[:,i])
        subdegrees[o] = len(o)
def rebase(x):
    i = int(np.argmax(subdegrees[Ti[E[:n],x[:n]]]))
    return Ti[i][x[T[i]]]
def conjugators(x,y,exist=False):
    col = P[:,x[0]]
    perm = np.argsort(col)
    sortedcol = col[perm]
    dest = Ti[E[:n],y[:n]]
    a = np.searchsorted(sortedcol,dest,side="left")
    lens = np.searchsorted(sortedcol,dest,side="right")-a
    total = 0
    for start in range(0,n,32):
        cnt = lens[start:start+32]
        if not cnt.any():
            continue
        i = np.repeat(np.arange(start,start+len(cnt)),cnt)
        offsets = a[start:start+32]-(np.cumsum(cnt)-cnt)
        h = perm[np.repeat(offsets,cnt)+np.arange(len(i))]
        for pt in base[1:]:
            good = T[i,P[h,x[pt]]]==y[T[i,P[h,pt]]]
            i,h = i[good],h[good]
            if not len(h):
                break
        if exist and len(h):
            return True
        total += len(h)
    return total
def cyclekey(x):
    used = bytearray(D)
    counts = Counter()
    for i in range(D):
        if not used[i]:
            j,k = i,0
            while not used[j]:
                used[j] = 1
                j,k = int(x[j]),k+1
            counts[k] += 1
    return tuple(sorted(counts.items()))

amb = []
buckets = defaultdict(list)
def fuse(x):
    key = cyclekey(x)
    x = rebase(x)
    for j in buckets[key]:
        if conjugators(x,amb[j][0],True):
            return j
    m = lcm(*(k for k,_ in key))
    c = S if m==1 else conjugators(x,x)
    assert c and S%c==0 and c%m==0
    j = len(amb)
    buckets[key].append(j)
    amb.append((x,m,c))
    return j

def matching(rows):
    edges = [[j for j,(mh,ch) in enumerate(rows) if mh==m and c%ch==0]
             for _,m,c in amb]
    owner = {}
    def augment(i,seen):
        for j in edges[i]:
            if j not in seen:
                seen.add(j)
                if j not in owner or augment(owner[j],seen):
                    owner[j] = i
                    return True
        return False
    return sum((Fraction(1,amb[i][2]) for i in sorted(range(len(amb)),key=lambda i:amb[i][2])
                if not augment(i,set())),Fraction())

basis = np.eye(7,dtype=int)
sing = int(np.flatnonzero(lengths==0)[0])
u = L[sing]
v = next(v for j,v in enumerate(L) if lengths[j]==0 and j!=sing
         and (u@v)%3==0 and not cross(u,v).any())
hexline = [lineid(t) for t in (u,v,(u+v)%3,(u-v)%3)]
objects = [
    ("norm-one line",np.arange(n,dtype=np.uint16).reshape(-1,1),reps),
]
for label,seed in [
    ("singular line",[sing]), ("norm-two line",[int(np.flatnonzero(lengths==2)[0])]),
    ("null two-space",hexline), ("octonion frame",[lineid(v) for v in basis]),
    ("quaternion algebra",[i for i,v in enumerate(L) if not v[3:].any()])]:
    dom,acts = orbit(seed)
    _,__,tmp,rs = subgroup_data(acts)
    del _,__,tmp
    objects.append((label,dom,rs))
    print("Constructed",label,"index",len(dom),"H-classes",len(rs),flush=True)

images = []
for label,dom,rs in objects:
    image,rows = set(),[]
    for x,ch in rs:
        j = fuse(x)
        _,m,c = amb[j]
        assert c%ch==0
        image.add(j)
        rows.append((m,ch))
    images.append((image,rows))
assert sum(S//c for _,m,c in amb)==S
print("Complete ambient (order,centralizer,multiplicity):",
      sorted((*k,v) for k,v in Counter((m,c) for _,m,c in amb).items()),flush=True)
for (label,dom,rs),(image,rows) in zip(objects,images):
    missing = Counter()
    fixed_sum = 0
    for j,(x,m,c) in enumerate(amb):
        fixed = int(np.count_nonzero(np.all(np.sort(x[dom],axis=1)==dom,axis=1)))
        assert bool(fixed)==(j in image)
        fixed_sum += fixed*(S//c)
        if not fixed:
            missing[m,c] += 1
    assert fixed_sum==S
    exact = sum((Fraction(k,c) for (m,c),k in missing.items()),Fraction())
    lo = matching(rows)
    assert lo<=exact
    print(label,"index",len(dom),"matching",lo,"exact",exact,"D",exact*S,
          "gap",exact-target,"missing (order,centralizer,multiplicity)",
          sorted((*key,val) for key,val in missing.items()),flush=True)

rows = [(1,1092),(13,13),(13,13)]
for t in (6,7):
    for j in range(1,t//2+1):
        rows.append((t//gcd(t,j),t*(2 if 2*j==t else 1)))
assert sum(1092//c for m,c in rows)==1092
lo = matching(rows)
print("G2(3)/PSL2(13): index",S//1092,"matching",lo,
      "EXCLUDED" if lo>=target else "UNRESOLVED; actual fusion required")
```
