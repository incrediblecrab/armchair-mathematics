```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
import numpy as np

# A closing tree with capacity 2 on every edge can connect ANY two
# zero-total boundary states: its unique edge residues are legal counts.
# Hence a directed ordinary cycle whose edges each support degrees 2,3,4
# suffices for all m>=3. Follow it for n=m-1 steps and then close. If
# the tree contributes d in [0,3], then 2n <= 3n+2-d <= 4n for n>=2.
H = np.array([(a,b,(-a-b)%3) for a,b in product(range(3),repeat=2)])
cols = [(a,b,(1-a-b)%3) for a,b in product(range(3),repeat=2)]
twists = {}
for cc in product(cols,repeat=3):
    U = np.array(cc).T
    a,b,c = U.tolist()
    det = sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
    if det%3:
        J = H@U.T%3
        twists.setdefault(tuple((3*J[:,0]+J[:,1]).tolist()),U.tolist())
assert len(twists)==48
actions = list(twists)
inv = np.argsort(actions,axis=1)

@lru_cache(None)
def selections(b):
    x = np.indices(tuple(n+1 for n in b),dtype=np.int16).reshape(9,-1)
    s = x.sum(axis=0,dtype=np.int16)
    ok = s%3==0
    return x[:,ok],81*(s[ok]//3)

def support(b):
    x,d = selections(tuple(sorted(b)))
    x = x[np.argsort(np.argsort(b,kind="stable"))]
    r = 3*((x[0]+x[1]+x[2])%3)+(x[3]+x[4]+x[5])%3
    c = 3*((x[0]+x[3]+x[6])%3)+(x[1]+x[4]+x[7])%3
    T = np.zeros(486,dtype=bool)
    T[d+9*r+c] = True
    return T.reshape(6,9,9)

trees = []
for edges in combinations(range(9),5):
    reach = {0}
    for _ in range(5):
        for e in edges:
            i,j = e//3,3+e%3
            if i in reach or j in reach:
                reach.update((i,j))
    if len(reach)==6:
        trees.append(tuple(2*int(i in edges) for i in range(9)))
D = np.stack([support(d)[:4].swapaxes(-1,-2) for d in trees])
assert D.shape==(81,4,9,9) and np.all(D.sum(axis=1)==1)

def pack(t):
    bits = t.reshape(*t.shape[:-3],324)
    padded = np.zeros((*bits.shape[:-1],384),dtype=bool)
    padded[...,:324] = bits
    return np.packbits(padded,axis=-1).view(np.uint64)

W = pack(D[:,::-1])
perms = list(permutations(range(3)))
rows = [[(i,j,n-i-j) for i in range(n+1) for j in range(n-i+1)] for n in range(16)]
def ordinary_reps():
    for s in range(16):
        for t in range(16-s):
            for a,b,c in product(rows[s],rows[t],rows[15-s-t]):
                if a<=b<=c:
                    R = (a,b,c)
                    O = {tuple(sorted(tuple(r[i] for i in p) for r in R)) for p in perms}
                    if R==min(O):
                        yield a+b+c,len(O)*len(set(permutations(R)))

def cycle_length(R):
    X = R.copy()
    for j in range(1,10):
        if np.trace(X):
            return j
        X = X @ R
    return 0

def periodic_test(B,ds):
    # A finite sufficient test even without the flexible cycle. Restrict
    # every prefix imbalance (degree minus 3 per ordinary interface) to
    # [-4,4], and detect exact repetition, retaining n mod 3.
    h = 4
    X = np.zeros((2*h+1,9,9),dtype=bool)
    X[h] = np.eye(9,dtype=bool)
    seen = {}
    ok = np.ones(len(ds),dtype=bool)
    first_miss = np.zeros(len(ds),dtype=int)
    for n in range(1,181):
        Y = np.zeros_like(X)
        for j in range(6):
            v = j-3
            lo,hi = max(0,-v),min(2*h+1,2*h+1-v)
            Y[lo+v:hi+v] |= X[lo:hi] @ B[j]
        X = Y
        if n%3!=2:
            available = (ds & X[h+2-np.arange(4)]).any(axis=(1,2,3))
            first_miss[ok & ~available] = n+1
            ok &= available
        key = (n%3,X.tobytes())
        if key in seen:
            return ok,first_miss,(seen[key],n-seen[key])
        seen[key] = n
    return np.zeros_like(ok),first_miss,None

hist = Counter()
periods = Counter()
capacities = Counter()
examples = {}
for A,size in ordinary_reps():
    # Earlier exact classification: no misses for max(A)<5. Four
    # disjoint triples guarantee both the degree-3 and degree-4 shortcut.
    if max(A)<5 or sum(a//3 for a in A)>=4:
        continue
    T = support(A)
    if T[3,0,0] and T[4,0,0]:
        continue
    B = np.ascontiguousarray(T.transpose(2,0,1)[inv].transpose(0,2,3,1))
    L = np.diagonal(B[:,3],axis1=1,axis2=2)
    hit = B[:,2:6] & (L[:,None,:,None] | L[:,None,None,:])
    live = ~np.any(pack(hit)[:,None,:] & W[None,:,:],axis=-1)
    for i in np.flatnonzero(live.any(axis=1)):
        ds = np.flatnonzero(live[i])
        weight = 9*size
        num = weight*len(ds)
        capacities[tuple(sorted(v for v in A if v))] += num
        ell = cycle_length(B[i,2] & B[i,3] & B[i,4])
        if ell:
            hist[("flexible cycle, shortest length",ell)] += num
        else:
            ok,miss,period = periodic_test(B[i],D[ds])
            periods[period] += weight*int(ok.sum())
            hist[("bounded-imbalance periodic certificate",)] += weight*int(ok.sum())
            if not ok.all():
                hist[("still unresolved",)] += weight*int((~ok).sum())
                j = np.flatnonzero(~ok)[0]
                examples.setdefault("unresolved",(A,trees[ds[j]],twists[actions[i]],int(miss[j]),period))

assert sum(hist.values())==1180980
print("universal tree closure: verified for every tree and all ordered state pairs:",81*9*9)
print("remaining 1,180,980 labeled triples, all-m classification:",dict(hist))
print("period certificates (start, period), if needed:",dict(periods))
print("remaining triples by nonzero ordinary capacities:",sorted(capacities.items()))
print("unresolved examples, if any:",examples)
```
