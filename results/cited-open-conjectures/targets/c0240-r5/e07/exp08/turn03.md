```python
import numpy as np
from fractions import Fraction

def run(m, h, B, split_rows):
    n = m*h
    full = (1 << n)-1
    U = np.uint64(full)
    T = [{((x+a)%m,(y+b)%h) for a,b in B} for y in range(h) for x in range(m)]
    pinned = T[0] | T[m]
    free = [(x,y) for x in range(m) for y in range(h) if (x,y) not in pinned]
    split = [p for p in free if p[0] in split_rows]
    rest = [p for p in free if p not in split]
    kill = {p: np.uint64(sum(1 << i for i,t in enumerate(T) if p in t)) for p in free}
    lut = np.array([i.bit_count() for i in range(256)],dtype=np.uint8)

    def pop(k):
        if hasattr(np,"bitwise_count"):
            return np.bitwise_count(k)
        return lut[np.ascontiguousarray(k).view(np.uint8).reshape(-1,8)].sum(1,dtype=np.uint8)

    def vr(k,d):
        return ((k << np.uint64(m*d)) & U) | (k >> np.uint64(n-m*d))

    def advance(k,w,p):
        z = k & (U ^ kill[p])
        if np.array_equal(k,z):
            return k,w*2
        ks = np.concatenate((k,z))
        ix = np.argsort(ks,kind="stable")
        ks = ks[ix]
        start = np.r_[0,np.flatnonzero(ks[1:] != ks[:-1])+1]
        return ks[start],np.add.reduceat(np.concatenate((w,w))[ix],start)

    # Exact maximum clique of each induced circulant on horizontal positions.
    # For graph type g, g's bit d-1 means distance +/-d is compatible.
    D = m//2
    table = np.zeros((1<<D,1<<m),dtype=np.uint8)
    for g in range(1<<D):
        adj = []
        for i in range(m):
            adj.append(sum(1<<j for j in range(m) if i!=j and
                           (g >> (min((j-i)%m,(i-j)%m)-1)) & 1))
        for s in range(1,1<<m):
            b = s & -s
            i = b.bit_length()-1
            table[g,s] = max(int(table[g,s^b]),1+int(table[g,s&adj[i]]))
    width = (1<<m)-1
    lows = [np.uint64(sum(((1<<(m-d))-1) << (j*m) for j in range(h)))
            for d in range(1,D+1)]
    # For a fixed minimum signature supported at one horizontal coordinate,
    # compute which horizontal positions of a partner pass ALL phase tests.
    pure = [7,11,15,31] if h==5 else [3,7]
    sh = (1+len(pure),n+1,n+1)
    mass = np.zeros(sh,dtype=np.int64)
    capmass = np.zeros(sh,dtype=np.int64)
    bins = (n+1)**2
    denom = np.zeros((n+1,n+1),dtype=np.int64)

    def accumulate(k,w):
        rotations = [k]+[vr(k,d) for d in range(1,h)]
        ok = np.ones(len(k),dtype=bool)
        for t in range(2,h//2+1):
            ok &= (k & rotations[t]) != 0
        k,w = k[ok],w[ok]
        if not len(k):
            return
        rotations = [a[ok] for a in rotations]
        anchors = pop(k & rotations[1])
        idx = pop(k).astype(np.intp)*(n+1) + anchors
        denom[:] += np.bincount(idx,weights=w,minlength=bins).astype(np.int64).reshape(n+1,n+1)
        g = np.zeros(len(k),dtype=np.uint8)
        for d,low in enumerate(lows,1):
            shifted = ((k & low) << np.uint64(d)) | ((k & (U ^ low)) >> np.uint64(m-d))
            good = np.ones(len(k),dtype=bool)
            for a in rotations:
                good &= (shifted & a) != 0
            g |= good.astype(np.uint8) << (d-1)
        phases = [(k >> np.uint64(m*j)) & np.uint64(width) for j in range(h)]
        for t,pat in enumerate([None]+pure):
            if pat is None:
                allowed = width
                slots = m
            else:
                allowed = np.full(len(k),width,dtype=np.uint64)
                for d in range(h):
                    meet = np.zeros(len(k),dtype=np.uint64)
                    for j in range(h):
                        if (pat >> j) & 1:
                            meet |= phases[(j+d)%h]
                    allowed &= meet
                slots = pop(allowed)
            cap = table[g,allowed]
            for acc,val in [(mass,slots),(capmass,cap)]:
                acc[t] += np.bincount(idx,weights=w*val,minlength=bins).astype(np.int64).reshape(n+1,n+1)

    for u in range(1<<len(split)):
        initial = U
        for j,p in enumerate(split):
            if not ((u>>j)&1):
                initial &= U ^ kill[p]
        k = np.array([initial],dtype=np.uint64)
        w = np.ones(1,dtype=np.int64)
        for p in rest:
            k,w = advance(k,w,p)
        for j in range(0,len(k),150000):
            accumulate(k[j:j+150000],w[j:j+150000])

    def undo(arr,r,mult):
        return sum(Fraction(int(arr[r:,a].sum())*mult,a) for a in range(1,n+1))
    print("n",n,"eligible",undo(denom,0,n),flush=True)
    for t,pat in enumerate([None]+pure):
        for r in (range(2,10) if pat is None else [pat.bit_count()]):
            # Divide by m for averaging the orbit cap over horizontal translates;
            # n/m = h is the remaining anchor correction factor.
            ub = undo(capmass[t],r,h)
            naive = undo(mass[t],r,h)
            print("pure pivot",pat,"min witnesses >=",r,
                  "pool",str(naive),"horizontal clique bound",str(ub),flush=True)

run(7,5,{(0,0),(0,1),(1,0),(1,2)},set())
run(13,3,{(0,0),(0,1),(1,0),(3,1),(9,2)},{11,12})
```
