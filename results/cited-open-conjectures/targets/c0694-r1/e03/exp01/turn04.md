```python
from collections import Counter
from functools import lru_cache
from itertools import permutations, product, combinations
from math import factorial, prod
import numpy as np
from scipy.sparse import csr_matrix

# Search for exact modular contradictions in the full pinned system. Restrict
# the *dual row support*, not the permissible center orbits. Rows may contain
# arbitrarily many exterior transpositions; at most three exterior letters
# need not belong to an entirely exterior fixed point or transposition.
N = 16
I = bytes(range(N))
swaps = tuple(combinations(range(N), 2))

@lru_cache(None)
def parts(n, cap=16):
    if n == 0:
        return ((),)
    return tuple((j,)+p for j in range(1, min(n,cap)+1)
                 for p in parts(n-j,j))

@lru_cache(None)
def gaps(n,k):
    if k == 1:
        return ((n,),)
    return tuple((i,)+p for i in range(n+1) for p in gaps(n-i,k-1))

@lru_cache(None)
def z(p):
    return prod(a**m*factorial(m) for a,m in Counter(p).items())

def experiment(cycles, defect):
    k = sum(map(len,cycles))
    c = bytearray(I)
    for cyc in cycles:
        for i,a in enumerate(cyc):
            c[a] = cyc[(i+1)%len(cyc)]
    c = bytes(c)
    rotations = []
    for shifts in product(*(range(len(cyc)) for cyc in cycles)):
        r = list(range(k))
        for cyc,s in zip(cycles,shifts):
            for i,a in enumerate(cyc):
                r[a] = cyc[(i+s)%len(cyc)]
        rotations.append((r,sorted(range(k),key=r.__getitem__)))

    @lru_cache(None)
    def canon(raw):
        variants = {bytes((r[raw[i]>>4]<<4) | (raw[i]&15) for i in inv)
                    for r,inv in rotations}
        return min(variants),len(variants)

    def decode(v):
        g = bytearray(I)
        j = k
        for i,q in enumerate(v[:k]):
            a = i
            for _ in range(q&15):
                g[a] = j
                a = j
                j += 1
            g[a] = q>>4
        for d in v[k:]:
            for i in range(d):
                g[j+i] = j+(i+1)%d
            j += d
        assert j == N
        return g

    def key(g):
        used = (1<<k)-1
        raw = bytearray(k)
        for i in range(k):
            j = g[i]
            d = 0
            while j >= k:
                used |= 1<<j
                j = g[j]
                d += 1
            raw[i] = (j<<4)|d
        un = 65535^used
        ext = []
        while un:
            i = (un&-un).bit_length()-1
            j,d = i,0
            while True:
                un ^= 1<<j
                j = g[j]
                d += 1
                if j == i:
                    break
            ext.append(d)
        return canon(bytes(raw))[0]+bytes(sorted(ext,reverse=True))

    sizes = {}
    def size(v):
        if v not in sizes:
            sizes[v] = canon(v[:k])[1]*factorial(16-k)//z(v[k:])
        return sizes[v]

    rows = []
    for sigma in permutations(range(k)):
        inv = sum(a>b for i,a in enumerate(sigma) for b in sigma[i+1:])
        for m in range(defect+1):
            exts = [p for p in parts(16-k-m) if
                    m+sum(a for a in p if a>2)<=defect and
                    (inv+m+sum(a-1 for a in p))%2]
            for gap in gaps(m,k):
                raw = bytes((a<<4)|d for a,d in zip(sigma,gap))
                if canon(raw)[0] == raw:
                    rows.extend(raw+bytes(p) for p in exts)
    rows.sort()
    assert len(rows)==len(set(rows))
    pins = {key(I),key(c)}
    forbidden = set()
    for pin in (I,c):
        g = bytearray(pin)
        for a,b in swaps:
            g[a],g[b] = g[b],g[a]
            for i,j in swaps:
                g[i],g[j] = g[j],g[i]
                forbidden.add(key(g))
                g[i],g[j] = g[j],g[i]
            g[a],g[b] = g[b],g[a]
    forbidden -= pins
    cols = {}
    dat,indices,ptr,bvec = [],[],[0],[]
    for v in rows:
        g = decode(v)
        hits = Counter()
        for i,j in swaps:
            g[i],g[j] = g[j],g[i]
            hits[key(g)] += 1
            g[i],g[j] = g[j],g[i]
        rhs = size(v)
        for u,h in hits.items():
            a,r = divmod(size(v)*h,size(u))
            assert not r and 1<=a<=120
            if u in pins:
                rhs -= a
            elif u not in forbidden:
                j = cols.setdefault(u,len(cols))
                dat.append(a)
                indices.append(j)
        ptr.append(len(dat))
        bvec.append(rhs)
    A = csr_matrix((np.array(dat,dtype=np.int32),indices,ptr),
                   shape=(len(rows),len(cols)))
    bvec = np.array(bvec,dtype=np.int64)
    print("branch",k,"defect",defect,"odd rows, free neighboring columns, nnz:",
          *A.shape,A.nnz,flush=True)

    for p in (2,3,5):
        B = A.copy()
        B.data %= p
        B.eliminate_zeros()
        incidence = B.copy()
        incidence.data[:] = 1
        live = np.ones(len(rows),dtype=bool)
        while True:
            singles = (incidence.T @ live.astype(np.int32))==1
            if not np.any(singles):
                break
            drop = (incidence @ singles.astype(np.int32))!=0
            live[drop] = False
        ids = np.flatnonzero(live)
        C = B[ids,:].tocsc()
        b = bvec[ids]%p
        # The eliminated coordinates of any dual certificate must be zero.
        # Test if the residual RHS belongs to the free column span over F_p.
        lengths = np.diff(C.indptr)
        order = np.flatnonzero(lengths)
        order = order[np.argsort(lengths[order],kind="stable")]
        if len(ids)>5000 and len(order)>10000:
            print(" p",p,"singleton peeling left",len(ids),"dual coordinates and",
                  len(order),"constraints; residual rank not tested",flush=True)
            continue
        piv = {}
        def reduce(v):
            while v:
                i = min(v)
                if i not in piv:
                    break
                t = v[i]
                for h,x in piv[i].items():
                    y = (v.get(h,0)-t*x)%p
                    if y:
                        v[h] = y
                    else:
                        v.pop(h,None)
            return v
        for j in order:
            sl = slice(C.indptr[j],C.indptr[j+1])
            v = reduce(dict(zip(map(int,C.indices[sl]),map(int,C.data[sl]))))
            if v:
                i = min(v)
                t = pow(v[i],-1,p)
                piv[i] = {h:(x*t)%p for h,x in v.items()}
        rem = reduce({i:int(x) for i,x in enumerate(b) if x})
        print(" p",p,"live",len(ids),"exact dual nullity",len(ids)-len(piv),
              "modular contradiction",bool(rem),flush=True)
        if rem:
            y = np.zeros(len(rows),dtype=np.int64)
            # Set one residual free coordinate, then back-substitute the pivots.
            h = min(rem)
            y[ids[h]] = pow(rem[h],-1,p)
            for i in sorted(piv,reverse=True):
                y[ids[i]] = -sum(x*int(y[ids[h]]) for h,x in piv[i].items()
                                 if h!=i)%p
            assert np.all((A.T@y)%p==0) and int((bvec%p)@y)%p==1
            print("CERTIFICATE (canonical marked-cycle key in hex, row weight):",
                  [(rows[i].hex(),int(y[i])) for i in np.flatnonzero(y)],flush=True)
            return
    canon.cache_clear()

for cycles in [((0,1,2,3,4),),((0,1,2,3),(4,5))]:
    experiment(cycles,3)
```
