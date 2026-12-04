```python
from itertools import product
from collections import Counter
import numpy as np
import random

# For a fixed three-state prefix, optimize over ALL 256^3 three-bit
# readouts, rather than sampling suffixes. A three-bit readout can be
# implemented by storing the state and the first two suffix bits.
rng = random.Random(3051251)
def wal(n):
    return np.array([[1-2*((s&t).bit_count()%2) for t in range(1<<n)]
                     for s in range(1<<n)], dtype=np.int64)
H = wal(3)
T = 1-2*((np.arange(256)[:,None] >> np.arange(8)) & 1)
C = T @ H
Q = np.arange(8)
tail_masks = (Q[:,None] >> np.arange(3)) & 1
def maskcost(w):
    a = np.zeros(1, dtype=np.int64)
    for wi in w:
        a = np.concatenate((a, a+wi*wi))
    return a

def compress(h, z):
    # For equal modular constraint signatures keep the best reward;
    # even a spurious collision can only raise the resulting upper bound.
    idx = np.lexsort((-z,h))
    keep = idx[np.r_[True,h[idx[1:]] != h[idx[:-1]]]]
    return h[keep],z[keep],keep

def optimize(rules, objective, salts):
    # A true readout must satisfy v . C[:,u] = 0 for each forbidden
    # row (v,u). Sum these equations modulo 2^64. No assumption of
    # collision-freeness is used for any negative conclusion.
    G = np.zeros((8,3), dtype=np.int64)
    for j,(u,v) in enumerate(rules):
        G[u] += salts[j]*v
    signatures = C @ G
    table = [compress(signatures[:,s], objective[:,s]) for s in range(3)]
    p = sorted(range(3),key=lambda s:len(table[s][0]))
    (a,x,ia),(b,y,ib),(c,z,ic) = [table[s] for s in p]
    want = -(a[:,None]+b)
    j = np.minimum(np.searchsorted(c,want),len(c)-1)
    good = c[j] == want
    assert np.any(good)  # includes the constant function
    rewards = np.where(good,x[:,None]+y+z[j],-10**15)
    i,k = map(int,np.unravel_index(rewards.argmax(),rewards.shape))
    codes = [None]*3
    for s,code in zip(p,(ia[i],ib[k],ic[j[i,k]])):
        codes[s] = int(code)
    return int(rewards[i,k]),codes

def prefix_flag(R,w):
    cost = maskcost(w)
    basis = []
    for m in np.argsort(-cost):
        if not m or not np.any(R[m]):
            continue
        if basis:
            u = R[basis[0],:2]
            v = R[m,:2]
            if u[0]*v[1] == u[1]*v[0]:
                continue
        basis.append(int(m))
        if len(basis)==2:
            break
    return [(0,0)]+[(m,int(cost[m])) for m in basis]

def make_routes(k,kind):
    N = 1<<k
    # Saturating counter, ternary reset/pass, or a fresh independently
    # chosen transition pair. Allow nonstationarity and state mergers.
    ids = np.arange(N)
    if kind == 3:
        # A wider prefix can also compute a three-valued threshold channel.
        a = np.array([rng.choice((1,1,1,2,3)) for _ in range(k)])
        values = (1-2*((ids[:,None]>>np.arange(k))&1)) @ a
        cuts = sorted(rng.sample(sorted(set(map(int,values)))[:-1],2))
        return (values>cuts[0]).astype(int)+(values>cuts[1]).astype(int)
    s = np.array([rng.randrange(3) for _ in range(4)])[ids%4]
    for i in range(2,k):
        mode = rng.randrange(4) if kind != 2 else 3
        if mode == 0:
            f,g = (0,0,1),(1,2,2)
        elif mode == 1:
            f,g = (0,1,2),tuple(rng.randrange(3) for _ in range(3))
        elif mode == 2:
            f,g = (1,0,2),(0,2,1)
        else:
            f,g = [tuple(rng.randrange(3) for _ in range(3)) for _ in range(2)]
        perm = rng.sample(range(3),3)
        f,g = [[perm[v[j]] for j in range(3)] for v in (f,g)]
        s = np.where((ids>>i)&1,np.array(f)[s],np.array(g)[s])
    return s

salts = np.array([rng.randrange(1,1<<52) for _ in range(24)],dtype=np.int64)
for k in (5,6,7,8):
    n=k+3
    den = 1<<n
    W = wal(k)
    single = 1<<np.arange(k)
    orientations = W[single,:1<<(k-1)].T
    seen = set()
    stats = Counter()
    nearest = None
    hit = None
    for trial in range(3500):
        route = make_routes(k,rng.randrange(4))
        # Quotient by state names.
        names = {}
        route = np.array([names.setdefault(int(i),len(names)) for i in route])
        if len(names)<3 or route.tobytes() in seen:
            continue
        R = W @ np.eye(3,dtype=np.int64)[route]
        if not np.all(np.any(R[single]!=0,axis=1)):
            continue
        seen.add(route.tobytes())
        for wi in range(4):
            if wi==0:
                w = np.ones(n,dtype=np.int64)
            elif wi==1:
                w = np.array([1]*k+[2,2,2])
            elif wi==2:
                w = np.array([rng.choice((1,1,2,3)) for _ in range(k)]+[2,3,4])
            else:
                w = np.array([rng.choice((1,2,3,4,5)) for _ in range(n)])
            flags = prefix_flag(R,w[:k])
            tail = tail_masks @ (w[k:]**2)
            fields = H[[1,2,4]].T @ w[k:]
            # Try the prefix orientation whose unconstrained optimum over
            # readouts is largest. Suffix flips are absorbed in the readout.
            linear = (orientations*w[:k]) @ R[single]
            raw = linear[:,:,None]+R[0,:,None]*fields
            t = int(np.abs(raw).sum(axis=(1,2)).argmax())
            obj = T @ raw[t].T
            upper = int(obj.max(axis=0).sum())
            # Every attainable maximum supported cost is a breakpoint of
            # the flag (or 0), even for a terminal column orthogonal to
            # several leading rows.
            budgets = sorted({c+int(y) for m,c in flags for y in tail
                              if 0<c+y and (c+y)*den**2 < upper**2},reverse=True)
            stats["oriented profiles"] += 1
            for B in budgets:
                rules = [(u,R[m]) for u in range(8) for m,c in flags
                         if c+int(tail[u])>B]
                val,codes = optimize(rules,obj,salts)
                stats["readout optimizations"] += 1
                if val*val>B*den**2:
                    if not all(int(v @ C[codes,u])==0 for u,v in rules):
                        stats["hash false positives"] += 1
                        continue
                    gate = T[codes][route,:]
                    spectrum = W @ gate @ H
                    cost = maskcost(w[:k])[:,None]+tail
                    exactB = int(cost[spectrum!=0].max())
                    aligned = int(w[:k] @ np.abs(spectrum[single,0])
                                  + w[k:] @ np.abs(spectrum[0,[1,2,4]]))
                    assert exactB<=B and aligned**2>exactB*den**2
                    hit = (route.tolist(),codes,w.tolist(),aligned,den,exactB)
                    break
                if val<den*max(w) or val*val==B*den**2:
                    continue
                if nearest is None or val**2*nearest[1]>nearest[0]**2*B:
                    nearest = (val,B,tuple(map(int,w)),codes)
            if hit:
                break
        if hit or len(seen)>=400:
            break
    print("n",n,"prefixes",len(seen),"counts",dict(stats),
          "best strict-below-one upper ratio as (numerator, budget, weights, codes)"
          " with denominator 2^n*sqrt(budget)",nearest,"verified hit",hit,flush=True)
    if hit:
        break
```
