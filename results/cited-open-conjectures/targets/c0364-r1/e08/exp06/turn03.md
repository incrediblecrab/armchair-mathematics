```python
from collections import Counter
from functools import cache
from itertools import accumulate
from time import monotonic
import numpy as np

# Test the slice with no singleton rows: both lambda and nu now have
# strictly positive adjacent gaps. Exhaust compositions by increasing area.
R, MAX = 9, 27
start = monotonic()
shapes = [[], [(1,)+(0,)*8]]
index = [{}, {shapes[1][0]: 0}]
edges = [None, None]
for k in range(2, MAX+1):
    ix, children, parents, rows = {}, [], [], []
    for p,s in enumerate(shapes[k-1]):
        for j in range(R):
            if j and s[j] == s[j-1]:
                continue
            t = s[:j]+(s[j]+1,)+s[j+1:]
            c = ix.setdefault(t, len(ix))
            children.append(c)
            parents.append(p)
            rows.append(j)
    shapes.append(list(ix))
    index.append(ix)
    edges.append(tuple(np.asarray(v) for v in (children, parents, rows)))

def extras(k, t):
    if k == 1:
        yield (t+2,)
    else:
        for x in range(t+1):
            for tail in extras(k-1,t-x):
                yield (x+2,)+tail

def boundary(a):
    lam = [0]*R
    for i in range(R-2,-1,-1):
        lam[i] = lam[i+1]+a[i+1]-1
    return tuple(lam), tuple(x+y for x,y in zip(lam,a))

# A state is (straight shape, row of the last outer-corner addition).
# Clipping at four preserves precisely the groups of multiplicity three.
seed = np.zeros((1,R),dtype=np.uint8)
seed[0,0] = 1
layers, last = [seed], ()
def base(a):
    global last
    N = sum(a)
    cuts = set(tuple(accumulate(a))[:-1])
    signs = tuple(k in cuts for k in range(1,N))
    b = 0
    while b < min(len(last),len(signs)) and last[b] == signs[b]:
        b += 1
    del layers[b+1:]
    for t in range(b,len(signs)):
        X = layers[-1]
        child, parent, j = edges[t+2]
        if signs[t]:
            C = X.cumsum(axis=1,dtype=np.uint8)-X
        else:
            C = X[:,::-1].cumsum(axis=1,dtype=np.uint8)[:,::-1]
        Y = np.zeros((len(shapes[t+2]),R),dtype=np.uint8)
        Y[child,j] = np.minimum(4,C[parent,j])
        layers.append(Y)
    last = signs
    return [shapes[N][i] for i in np.flatnonzero(layers[-1].sum(axis=1)==3)]

def base_words(s):
    out = []
    def walk(k,s,j,rev):
        if k == 1:
            out.append(''.join(str(x+1) for x in rev[::-1]))
            return
        t = s[:j]+(s[j]-1,)+s[j+1:]
        counts = layers[k-2][index[k-1][t]]
        for u in np.flatnonzero(counts):
            if (j>u) == last[k-2]:
                walk(k-1,t,int(u),rev+(int(u),))
    for j in np.flatnonzero(layers[-1][index[sum(s)][s]]):
        walk(sum(s),s,int(j),(int(j),))
    assert len(out) == len(set(out)) == 3
    return sorted(out)

def ordinary_lr(a, mu, M):
    target = tuple(M*v for v in mu if v)
    h = len(target)
    L = tuple(M*v for v in a)
    suffix = [sum(L[i:]) for i in range(R+1)]

    @cache
    def visit(i,p,top):
        if i == R:
            return int(p == target)
        if top and top[0] == h-1:
            return 0
        rem = R-1-i
        # Each later row adds a horizontal strip to the prefix partition.
        low = [max(0,target[j+rem]-p[j]) if j+rem<h else 0 for j in range(h)]
        # Every later row has M overlapped cells in which 1 is forbidden.
        low[0] = max(low[0],target[0]-p[0]-suffix[i+1]+M*rem)
        cap = [target[0]-p[0]] + [
            min(target[j]-p[j],p[j-1]-p[j]) for j in range(1,h)
        ]
        if any(x>y for x,y in zip(low,cap)):
            return 0
        floor = [0]+list(accumulate(low))
        ceil = [0]+list(accumulate(cap))
        if not floor[-1] <= L[i] <= ceil[-1]:
            return 0
        # A lower row has its M largest letters below the M smallest of
        # the upper row. Compare those two sorted tuples by threshold counts.
        need = [sum(v>=j-1 for v in top) for j in range(h)]
        x = [0]*h
        def choose(j,left):
            if j < 0:
                q = tuple(u+v for u,v in zip(p,x))
                tail = tuple(v for v in reversed(range(h)) for _ in range(x[v]))[-M:]
                return visit(i+1,q,tail)
            lo = max(low[j],left-ceil[j],need[j]-(L[i]-left))
            hi = min(cap[j],left-floor[j])
            n = 0
            for z in range(lo,hi+1):
                x[j] = z
                n += choose(j-1,left-z)
            return n
        return choose(h-1,L[i])

    result = visit(0,(0,)*h,())
    visit.cache_clear()
    return result

total, shown = Counter(), set()
for N in range(18,MAX+1):
    hist, ncomp = Counter(), 0
    partial = False
    for a in extras(R,N-18):
        if monotonic()-start > 260:
            partial = True
            break
        for mu in base(a):
            f2 = ordinary_lr(a,mu,2)
            hist[f2] += 1
            if f2 not in shown or f2 not in (5,6):
                lam,nu = boundary(a)
                assert ordinary_lr(a,mu,1) == 3
                print("certificate: a, lambda, mu, nu =",a,lam,mu,nu,
                      "base reverse-row words =",base_words(mu),
                      "F(2) =",f2,flush=True)
                shown.add(f2)
            if f2 not in (5,6):
                raise SystemExit
        ncomp += 1
    total.update(hist)
    print("area",N,"complete" if not partial else "partial",
          "compositions",ncomp,"doubled histogram",sorted(hist.items()),
          "elapsed",round(monotonic()-start,1),flush=True)
    if partial:
        break
print("total doubled histogram",sorted(total.items()))
```
