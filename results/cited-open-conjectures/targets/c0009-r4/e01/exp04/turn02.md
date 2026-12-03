```python
import time
from itertools import permutations, combinations
from collections import Counter
import numpy as np

rng = np.random.default_rng(4702)
ids = np.arange(8)
red = ~np.isin((ids[:, None] - ids) % 8, (1, 4, 7))

# A repeatable certificate: take k vertices from each of the two outer
# copies of W, alternating sides, with the final label red to the first.
def closed_layer(w):
    for k in range(8, 2, -1):
        p = np.array(list(combinations(range(8), k)))
        x = w[p][:, None, :]
        y = w[p[:, ::-1]][None, :, :]
        ok = (red[x, y] & red[np.roll(x, -1, axis=2), y]).all(axis=2)
        if ok.any():
            i, j = np.argwhere(ok)[0]
            return 2*k, (p[i].tolist(), p[j, ::-1].tolist())
    raise AssertionError("a red three-label clique gives k=3")

seeds = [np.array((0,) + p) for p in permutations(range(1,8))
         if p < tuple(-v % 8 for v in p)
         and all(not red[x,y] for x,y in zip((0,)+p, ((0,)+p)[::-1]))]
layer_hist = Counter()
for w in seeds:
    m, cert = closed_layer(w)
    layer_hist[m] += 1
print("h=1 repeatable two-copy lengths", sorted(layer_hist.items()), flush=True)

def evaluate(w):
    z, n = w.shape
    L = np.ones((z,n), dtype=np.uint8)
    R = L.copy()
    # The boundary values include the best chain for every starting vertex.
    A = np.empty((z,2*n), dtype=np.uint8)
    A[:, :2] = 1
    for d in range(1,n):
        e = red[w[:, :-d], w[:, d:]]
        a, b = L[:, :-1], R[:, 1:]
        L, R = np.maximum(a, (b+1)*e), np.maximum(b, (a+1)*e)
        A[:, 2*d], A[:, 2*d+1] = L[:, -1], R[:, 0]
    mx = A.max(axis=1)
    cost = np.log2(np.exp2(3.0*(A.astype(float)-mx[:,None])).sum(axis=1))/3 + mx
    return mx, cost

def search(n, seconds):
    rows = 640
    ix = np.arange(rows)
    j = np.arange(16)[None, :]
    tok = np.argsort(rng.random((rows,16)), axis=1)
    # Start with a genuine pair of runs for each label.
    bad = ((np.diff(tok % 8, axis=1)) == 0).any(axis=1)
    while bad.any():
        tok[bad] = np.argsort(rng.random((bad.sum(),16)), axis=1)
        bad = ((np.diff(tok % 8, axis=1)) == 0).any(axis=1)
    if n == 32:
        half = rng.integers(1,4, size=(rows,8))
        width = np.hstack((half, 4-half))
    else:
        width = np.ones((rows,16),dtype=int)
        for _ in range(4):
            width[ix,rng.integers(16,size=rows)] += 1

    def expand(o, d):
        return np.repeat((o%8).ravel(), np.take_along_axis(d,o,axis=1).ravel()
                         ).reshape(rows,n).astype(np.uint8)

    w = expand(tok,width)
    m, cost = evaluate(w)
    best = int(m.min())
    witness = w[m.argmin()].copy()
    oldt, oldw, oldc = tok.copy(), width.copy(), cost.copy()
    deadline = time.monotonic() + seconds
    step = scored = 0
    while step < 2400 and time.monotonic() < deadline:
        typ = rng.integers(10, size=rows)
        a,b = rng.integers(16,size=(2,rows))
        lo, hi = np.minimum(a,b)[:,None], np.maximum(a,b)[:,None]
        swap = np.where(j==a[:,None], b[:,None], np.where(j==b[:,None], a[:,None], j))
        rev = np.where((lo<=j)&(j<=hi), lo+hi-j, j)
        ins = np.where(j==b[:,None], a[:,None],
                       np.where((a[:,None]<=j)&(j<b[:,None]), j+1,
                                np.where((b[:,None]<j)&(j<=a[:,None]), j-1, j)))
        perm = np.where(typ[:,None]<2,swap,np.where(typ[:,None]<4,rev,
                        np.where(typ[:,None]<6,ins,j)))
        t = np.take_along_axis(tok,perm,axis=1)
        # Exchanging two label names changes their blue neighborhoods.
        u,v = (a%8)[:,None], (b%8)[:,None]
        t = np.where((typ==6)[:,None],
                     8*(t//8)+np.where(t%8==u,v,np.where(t%8==v,u,t%8)),t)
        d = width.copy()
        q = typ>=7
        if n==32:
            u = a%8
            f = rng.integers(1,4,size=rows)
            d[ix[q],u[q]], d[ix[q],8+u[q]] = f[q], 4-f[q]
        else:
            u = np.argmax(np.where(d>1,rng.random(d.shape),-1),axis=1)
            d[ix[q],u[q]] -= 1
            d[ix[q],b[q]] += 1
        good = (np.diff(t%8,axis=1)!=0).all(axis=1)
        w = expand(t,d)
        m, c = evaluate(w)
        scored += good.sum()
        i = np.where(good,m,100).argmin()
        if good[i] and m[i]<best:
            best, witness = int(m[i]), w[i].copy()
            print("new",n,best,''.join(map(str,witness.tolist())), "step",step, flush=True)
        temperature = 0.92*(0.065/0.92)**((step%96)/95)
        acc = good & ((c<=cost) | (np.log(rng.random(rows))*temperature < cost-c))
        tok[acc], width[acc], cost[acc] = t[acc], d[acc], c[acc]
        save = cost<oldc
        oldt[save], oldw[save], oldc[save] = tok[save],width[save],cost[save]
        if step%96 == 95:
            take = rng.random(rows)<0.6
            source = ix.copy()
            elite = np.argsort(oldc)[:rows//8]
            borrow = rng.random(rows)<0.30
            source[borrow] = rng.choice(elite,size=borrow.sum())
            tok[take],width[take],cost[take] = oldt[source[take]],oldw[source[take]],oldc[source[take]]
        step += 1
        if best <= (8 if n==20 else 13):
            break
    print("summary",n,"steps",step,"legal proposals",int(scored),
          "best",best,''.join(map(str,witness.tolist())),flush=True)

search(32,118)
search(20,115)
```
