```python
from math import prod
from collections import Counter
import numpy as np

def lut(cols):
    a = np.zeros(1 << len(cols), np.uint16)
    for i,c in enumerate(cols):
        a[1<<i:2<<i] = a[:1<<i] ^ c
    return a

def geom(r,s):
    n = 2*r
    x = np.arange(1<<n, dtype=np.uint16)
    lo = ((1<<n)-1)//3
    dual = ((x & lo)<<1) | ((x>>1)&lo)
    par = np.array([i.bit_count()%2 for i in range(len(x))], np.uint16)
    q = par[x & (x>>1) & lo] ^ (s*par[x>>(n-2)])
    return x,dual,par,q

def profile(g,x,dual,par,q):
    N = lut(g)^x
    w = x
    c = q.astype(np.uint32)
    ht = np.zeros(len(x),np.uint32)
    le = ht.copy()
    for j in range(1,len(g)+1):
        le += (w!=0)
        w = N[w]
        ht[w] = j
        c |= par[dual & w].astype(np.uint32)<<j
        if not w.any():
            break
    assert not w.any()
    c = (c*16 + ht)*16 + le
    keys,colors,counts = np.unique(c,return_inverse=True,return_counts=True)
    return (keys.tobytes(),counts.tobytes()), (N,colors.astype(np.int64))

# Individualize basis vectors. Refining color(x) by color(x+v) on
# *all* vectors detects obstructions before branching on the next vector.
def equivalent(src,dst,x,q):
    N,A = src
    M,B = dst
    K = len(x)
    def visit(A,B,S,T):
        if len(S)==K:
            f = np.empty(K,np.uint16)
            f[S] = T
            assert np.array_equal(f[N],M[f]) and np.array_equal(q,q[f])
            return True
        inside = np.zeros(K,bool)
        inside[S] = True
        elig = x[inside[N] & ~inside]
        hist = np.bincount(A)
        v = int(elig[np.argmin(hist[A[elig]])])
        j = int(np.flatnonzero(S==N[v])[0])
        cand = x[(B==A[v]) & (M==T[j]) & ~np.isin(x,T)]
        raw = A*K + A[x^v]
        keys, inv, counts = np.unique(raw,return_inverse=True,return_counts=True)
        for w in cand:
            if not np.array_equal(A[S^v], B[T^w]):
                continue
            keys1,inv1,counts1 = np.unique(B*K+B[x^w],return_inverse=True,return_counts=True)
            if np.array_equal(keys,keys1) and np.array_equal(counts,counts1):
                if visit(inv,inv1,np.r_[S,S^v],np.r_[T,T^w]):
                    return True
        return False
    return visit(A,B,x[:1],x[:1])

def order(r,s):
    return 2*2**(r*(r-1))*(2**r-(-1)**s)*prod(4**i-1 for i in range(1,r))

for s in (0,1):
    previous = [((1,2),1)]
    for r in range(2,7):
        x,dual,par,q = geom(r,s)
        y,dual0,par0,q0 = geom(r-1,s)
        singular = len(x)-int(q.sum())-1
        buckets = {}
        for h,hsize in previous:
            N0 = lut(h)^y
            image = np.unique(N0)
            red = np.full(len(y),65535,np.uint16)
            for t in range(len(y)):
                if red[t]==65535:
                    red[t^image]=t
            roots = y[(N0==0)&(q0==1)&(red!=0)]
            dualroots = dual0[roots]
            pending = set(map(int,np.unique(red)))
            while pending:
                t = min(pending)
                orbit = {t}
                queue = [t]
                for v in queue:
                    for w in np.unique(red[v ^ roots[par0[v & dualroots]!=0]]):
                        w = int(w)
                        if w not in orbit:
                            orbit.add(w)
                            queue.append(w)
                pending.difference_update(orbit)
                g = (1, 2^(t<<2)^int(q0[t])) + tuple(
                    (z<<2)^int(par0[z & dual0[t]]) for z in h)
                key,obj = profile(g,x,dual,par,q)
                rows = buckets.setdefault(key,[])
                for row in rows:
                    if equivalent(row[1],obj,x,q):
                        break
                else:
                    row = [g,obj,0]
                    rows.append(row)
                row[2] += hsize*len(image)*len(orbit)
        previous = []
        for rows in buckets.values():
            for g,(N,col),countP in rows:
                fixed = int(np.count_nonzero((N==0)&(q==0)))-1
                size,rem = divmod(singular*countP,fixed)
                assert rem==0 and order(r,s)%size==0
                previous.append((g,size))
        assert sum(size for g,size in previous)==2**(2*r*(r-1))
        print("r, minus, full-O centralizer orders of even unipotent classes:",
              r,s,sorted(order(r,s)//z for g,z in previous),flush=True)
```
