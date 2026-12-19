```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, groupby, product
import numpy as np

# Try to upgrade the M=2,3 screen to an all-scale certificate for the same box.
@cache
def lr(a, b, z):
    n = len(z)
    if sum(a) + sum(b) != sum(z) or any(t < max(x,y) for x,y,t in zip(a,b,z)):
        return 0
    @cache
    def row(i, used, prev):
        if i == n:
            return int(used == b)
        k, s = i+1, z[i]-a[i]
        cap = [b[j]-used[j] for j in range(k)]
        for j in range(1,k):
            cap[j] = min(cap[j], used[j-1]-used[j])
        suf = [0]*(k+1)
        for j in reversed(range(k)):
            suf[j] = suf[j+1]+cap[j]
        if suf[0] < s:
            return 0
        x = [0]*n
        def fill(j, left, above):
            if j == k:
                return int(left == 0) and row(i+1, tuple(u+v for u,v in zip(used,x)), tuple(x))
            hi = min(left,cap[j])
            if i:
                hi = min(hi, a[i-1]-a[i]+above-(s-left))
            ans = 0
            for t in range(max(0,left-suf[j+1]), hi+1):
                x[j] = t
                ans += fill(j+1,left-t,above+prev[j])
            return ans
        return fill(0,s,0)
    out = row(0,(0,)*n,(0,)*n)
    row.cache_clear()
    return out

@cache
def norm(p, dual=False):
    if dual:
        return tuple(p[0]-v for v in reversed(p))
    return tuple(v-p[-1] for v in p)

def catalog(n,d,upper):
    shapes = [t[::-1] for t in combinations_with_replacement(range(5),n)]
    size = defaultdict(list)
    for t in shapes:
        size[sum(t)].append(t)
    table = {}
    for x,y in product(shapes,repeat=2):
        for z in size[sum(x)+sum(y)+(-d if upper else d)]:
            k = tuple(sorted((norm(x,upper),norm(y,upper),norm(z,not upper))))
            if k not in table:
                table[k] = [0,(x,y,z)]
            table[k][0] += 1
    return table

@cache
def pieri(z,d,upper):
    out = []
    for inds in combinations_with_replacement(range(len(z)),d):
        w = list(z)
        for j in inds:
            w[j] += 1 if upper else -1
        if w[-1] < 0 or any(i<j for i,j in zip(w,w[1:])):
            continue
        small,big = (z,w) if upper else (w,z)
        horizontal = all(i>=j for i,j in zip(small,big[1:]))
        vertical = len(set(inds)) == d
        out.append((tuple(w),horizontal,vertical))
    return out

def base(rep,d,upper):
    x,y,z = rep
    h = v = 0
    for w,hor,ver in pieri(z,d,upper):
        coeff = lr(x,y,w)
        h += hor*coeff
        v += ver*coeff
    return (h,) if d == 1 else (h,v)

@cache
def subsets(n,r):
    allidx = tuple(range(n))
    out = []
    for I in combinations(allidx,r):
        part = tuple(i-j for j,i in reversed(tuple(enumerate(I))))
        Ic = tuple(i for i in allidx if i not in I)
        out.append((I,Ic,part,sum(part)))
    return out

@cache
def horns(n):
    rows, masks = [], []
    for r in sorted(range(1,n),key=lambda r:(max(r,n-r),r)):
        items = subsets(n,r)
        bysize = defaultdict(list)
        for entry in items:
            bysize[entry[3]].append(entry)
        for I,Ic,x,s in items:
            for J,Jc,y,t in items:
                for K,Kc,z,_ in bysize[s+t]:
                    if lr(x,y,z) != 1:
                        continue
                    rows.append(((I,J,K),(Ic,Jc,Kc)))
                    masks.append([int(i in I) for i in range(n)]+
                                 [int(i in J) for i in range(n)]+
                                 [-int(i in K) for i in range(n)])
    return rows,np.asarray(masks,dtype=np.int16).reshape((-1,3*n))

def runs(p):
    return tuple(sum(1 for _ in g) for _,g in groupby(p))

@cache
def hive_bound(pattern):
    # Fixed boundary: a constant-slope run of length k forces parallel
    # differences on the next k-1 layers of its triangular patch.
    n = sum(pattern[0])
    nodes = [(i,j,n-i-j) for i in range(n+1) for j in range(n-i+1)]
    parent = {p:p for p in nodes}
    def find(p):
        while parent[p] != p:
            parent[p] = parent[parent[p]]
            p = parent[p]
        return p
    def join(p,q):
        parent[find(p)] = find(q)
    for p in nodes:
        if 0 in p:
            join(p,nodes[0])
    for side,blocks in enumerate(pattern):
        pos = 0
        for k in blocks:
            for layer in range(1,k):
                prev = None
                for t in range(pos,pos+k-layer+1):
                    p = [0]*3
                    p[side] = n-layer-t
                    p[(side+1)%3] = t
                    p[(side+2)%3] = layer
                    p = tuple(p)
                    if prev is not None:
                        join(prev,p)
                    prev = p
            pos += k
    return len({find(p) for p in nodes})-1

def dimbound(a,b,z):
    return hive_bound((runs(a),runs(b),runs(z[::-1])))

def restrict(triple,selection):
    return tuple(tuple(p[i] for i in I) for p,I in zip(triple,selection))

def invkey(a,b,z):
    return tuple(sorted((norm(a),norm(b),norm(z,True))))

def restore(key):
    a,b,w = key
    det,rem = divmod(sum(map(sum,key)),len(a))
    assert rem == 0
    z = tuple(det-v for v in reversed(w))
    assert z[-1] >= 0
    return a,b,z

leaf_stats = Counter()
unresolved = {}
@cache
def degree_cert(key):
    triple = restore(key)
    a,b,z = triple
    n = len(a)
    h = dimbound(a,b,z)
    if h <= 2:
        leaf_stats[n,h,"patch"] += 1
        return h
    rows,masks = horns(n)
    v = np.asarray(a+b+z,dtype=np.int16)
    slacks = masks@v
    assert np.all(slacks>=0)
    equal = np.flatnonzero(slacks == 0)
    if equal.size:
        return split_cert(triple,rows[int(equal[0])])
    c = lr(a,b,z)
    assert c in (1,3)
    leaf_stats[n,h,"Fulton" if c==1 else "unresolved"] += 1
    if c == 1:
        return 0
    unresolved.setdefault((n,h),triple)
    return h

def split_cert(triple,split):
    # Prime base multiplicity: both factors are positive and at most
    # one can grow, by Horn factorization and Fulton's theorem.
    return max(degree_cert(invkey(*restrict(triple,indices))) for indices in split)

total = Counter()
for d in (1,2):
    tables = {}
    for upper,n in product((True,False),(3,4)):
        groups = defaultdict(list)
        for weight,rep in catalog(n,d,upper).values():
            s = base(rep,d,upper)
            if any(s):
                groups[s].append((weight,rep))
        tables[upper,n] = groups
    for n,l in product((3,4),repeat=2):
        rows,masks = horns(n+l)
        T = d+4
        def bundle(entries,upper):
            weights,reps = zip(*entries)
            newreps,vecs = [],[]
            for rep in reps:
                if upper:
                    p = tuple(tuple(x+(1+(i==2))*T for x in t) for i,t in enumerate(rep))
                    padded = tuple(t+(0,)*l for t in p)
                else:
                    p = rep
                    padded = tuple((0,)*n+t for t in p)
                newreps.append(p)
                vecs.append(sum(padded,()))
            return weights,newreps,np.asarray(vecs,dtype=np.int16)@masks.T
        U,V = tables[True,n],tables[False,l]
        hits = [(s,t) for s in U for t in V if sum(i*j for i,j in zip(s,t))==3]
        ub = {s:bundle(U[s],True) for s in {s for s,t in hits}}
        vb = {t:bundle(V[t],False) for t in {t for s,t in hits}}
        hist = Counter()
        kcount = 0
        for s,t in hits:
            uw,ur,us = ub[s]
            vw,vr,vs = vb[t]
            for i,up in enumerate(ur):
                eq = vs == -us[i]
                js = np.where(eq.any(axis=1), eq.argmax(axis=1), -1)
                for j,lo in enumerate(vr):
                    kcount += 1
                    triple = tuple(x+y for x,y in zip(up,lo))
                    splitno = int(js[j])
                    if splitno >= 0:
                        bound = split_cert(triple,rows[splitno])
                    else:
                        bound = degree_cert(invkey(*triple))
                    hist[bound] += uw[i]*vw[j]
        total.update(hist)
        print("slack, lengths, normalized pairs, ordered tuples by certified degree bound:",
              d,n,l,kcount,dict(sorted(hist.items())),flush=True)
print("totals",dict(sorted(total.items())))
print("distinct leaf certificates (rank,bound,method)",sorted(leaf_stats.items()))
print("unresolved representatives",unresolved)
```
