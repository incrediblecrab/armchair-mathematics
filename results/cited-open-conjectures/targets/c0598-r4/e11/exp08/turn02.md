```python
from itertools import combinations
from collections import Counter
import numpy as np

V = range(50)
F = (1 << 50) - 1
def tr(v,a,b):
    return 25*(v//25)+5*((v//5+a)%5)+(v+b)%5
def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z

H = [0]*50
def add(g,u,v):
    g[u] |= 1<<v
    g[v] |= 1<<u
for x in range(5):
    for y in range(5):
        u = 5*x+y
        add(H,u,tr(u,0,1))
        add(H,u+25,tr(u+25,0,2))
        for t in range(5):
            add(H,u,25+5*t+(y+(t-x)**2)%5)
def partitions(p=(0,)):
    if len(p)==7:
        yield p
    else:
        for i in range(max(p)+2):
            yield from partitions(p+(i,))
P = list(partitions())
def graph(i,j):
    g = H.copy()
    for c in V:
        s = c//25
        p = P[(i,j)[s]]
        ns = [tr(v,c//5,c%5) for v in bits(H[25*s])]
        for a,b in combinations(range(7),2):
            if p[a]==p[b]:
                add(g,ns[a],ns[b])
    return g

U = np.uint64
pc = np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
shuffles = {}
rot = {}
for a in range(5):
    for b in range(5):
        p = np.array([tr(v,-a,-b) for v in V],dtype=np.int32)
        shuffles[a,b] = (2500*p[:,None,None]+50*p[None,:,None]+p[None,None,:])
for n,steps in [(5,range(1,5)),(25,range(5,25,5))]:
    for k in steps:
        lo = sum(1<<v for v in V if v%n < n-k)
        rot[n,k] = U(lo),U(F^lo)
def shift(z,a,b):
    for n,k in [(5,b),(25,5*a)]:
        if k:
            l,h = rot[n,k]
            z = ((z&l)<<k) | ((z&h)>>(n-k))
    return z
for a in range(5):
    for b in range(5):
        ids = np.array([1<<v for v in V],dtype=U)
        assert np.array_equal(shift(ids,a,b),[1<<tr(v,a,b) for v in V])

def solve4(g):
    cl = [m | (1<<v) for v,m in enumerate(g)]
    clarr = np.array(cl,dtype=U)
    common = clarr[:,None,None] | clarr[None,:,None] | clarr[None,None,:]
    W = np.array([U(F) ^ (common | U(cl[v])) for v in (0,25)])
    moves = [list(bits(m)) for m in cl]
    lut = np.zeros((7,256),dtype=U)
    for k in range(7):
        for i in range(1,256):
            v = 8*k+(i&-i).bit_length()-1
            lut[k,i] = lut[k,i&(i-1)] | U(cl[v] if v<50 else 0)

    def stats(w):
        # Counts ordered cop tuples, including repetitions, without quotienting.
        return (25*int(np.count_nonzero(w)),
                25*int(pc[w.view(np.uint8)].sum(dtype=np.uint64)))
    hist = [stats(W)]
    opener = None
    while hist[-1][0]:
        reply = np.zeros_like(W)
        for k in range(7):
            reply |= lut[k,((W>>(8*k)) & 255).astype(np.uint8)]
        # Universal quantification over moves by cops 2,3,4 is separable.
        for axis in (1,2,3):
            old = np.moveaxis(reply,axis,0)
            new = np.empty_like(old)
            for u,ds in enumerate(moves):
                z = new[u]
                z[...] = old[ds[0]]
                for d in ds[1:]:
                    z &= old[d]
            reply = np.moveaxis(new,0,axis)
        flat = [np.ascontiguousarray(t).ravel() for t in reply]
        nw = W.copy()
        for s in (0,1):
            # For cop 1 moving to d, normalize d to its side's origin.
            for d in moves[25*s]:
                a,b = (d//5)%5,d%5
                t = flat[d//25][shuffles[a,b]]
                nw[s] &= shift(t,a,b)
                if not nw[s].any():
                    break
        if opener is None and np.any(nw==0):
            s,b,c,d = map(int,np.unravel_index(int(np.argmin(nw)),nw.shape))
            assert nw[s,b,c,d]==0
            opener = (len(hist),25*s,b,c,d)
        if np.array_equal(nw,W):
            break
        W = nw
        hist.append(stats(W))
    return hist,opener

cases = ([(i,3) for i in (51,88,142,181,197,202)]
         + [(103,j) for j in (840,847,854,861,868,875)])
profiles = Counter()
for i,j in cases:
    g = graph(i,j)
    hist,opener = solve4(g)
    profiles[tuple(hist)] += 1
    print((i,j),"degrees",(g[0].bit_count(),g[25].bit_count()),
          "first empty row (round,cops)",opener,
          "fixed-point nonempty ordered rows/states",hist[-1],flush=True)
print("Deletion profiles (ordered nonempty rows, states), multiplicity:")
for h,n in profiles.items():
    print(h,n)
```
