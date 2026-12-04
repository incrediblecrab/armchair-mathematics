```python
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
from math import comb
import numpy as np

# Resolve the triples not covered by the m=2 one-loop extension.
# An anchored witness at m0 extends to all m >= m0.
H = np.array([(a,b,(-a-b)%3) for a,b in product(range(3),repeat=2)])
cols = [(a,b,(1-a-b)%3) for a,b in product(range(3),repeat=2)]
twists = {}
for cc in product(cols,repeat=3):
    U = np.array(cc).T
    a,b,c = U.tolist()
    det = sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))
    if det%3:
        V = H@U.T%3
        twists.setdefault(tuple((3*V[:,0]+V[:,1]).tolist()),U.tolist())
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

def pack(t):
    bits = t.reshape(*t.shape[:-3],324)
    padded = np.zeros((*bits.shape[:-1],384),dtype=bool)
    padded[...,:324] = bits
    return np.packbits(padded,axis=-1).view(np.uint64)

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
assert len(trees)==81
W = pack(np.stack([support(D)[3::-1].swapaxes(-1,-2) for D in trees]))

def closes(paths,n):
    h = 3*n+2  # n ordinary interfaces, one tree, target degree 3m-1
    Z = pack(paths[:,h-3:h+1])
    return np.any(Z[:,None,:] & W[None,:,:],axis=-1)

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

classified = Counter()
no_walk = Counter()
examples = {}
for A,size in ordinary_reps():
    weight = 9*size  # nine full twists per induced action
    if max(A)<5:
        # All of these had an anchored m=2 witness in the preceding run.
        classified["anchored at m=2"] += weight*48*81
        continue
    T = support(A)
    B = np.ascontiguousarray(T.transpose(2,0,1)[inv].transpose(0,2,3,1))
    L = np.diagonal(B[:,3],axis1=1,axis2=2)
    full = B
    hit = B & (L[:,None,:,None] | L[:,None,None,:])
    live = ~closes(hit,1)
    classified["anchored at m=2"] += weight*int((~live).sum())
    if not live.any():
        continue
    if T[3,0,0] and T[4,0,0]:
        # Empty closing interface, two degree-4 ordinary zero-state loops,
        # and m-3 degree-3 ordinary zero-state loops: degree 3m-1.
        classified["two degree-4 zero-state loops for m>=3"] += weight*int(live.sum())
        continue
    ids = np.arange(48)
    for n in range(2,7):
        keep = live.any(axis=1)
        ids,B,L,full,hit,live = (arr[keep] for arr in (ids,B,L,full,hit,live))
        f = np.zeros((len(ids),5*n+1,9,9),dtype=bool)
        g = np.zeros_like(f)
        # Boolean matrix products: full tracks existence; hit also requires
        # a visited state admitting a degree-3 ordinary self-loop.
        for j in range(6):
            sl = slice(j,j+full.shape[1])
            step = B[:,j:j+1]
            f[:,sl] |= full @ step
            g[:,sl] |= hit @ step
        full,hit = f, g | (f & L[:,None,None,:])
        m = n+1
        absent = live & ~closes(full,n)
        if absent.any():
            no_walk[m] += weight*int(absent.sum())
            i,j = np.argwhere(absent)[0]
            examples.setdefault(("absent",m),(A,trees[j],twists[actions[ids[i]]]))
        good = live & closes(hit,n)
        classified[f"first anchored at m={m} after shortcuts"] += weight*int(good.sum())
        live &= ~good
        if not live.any():
            break
    if live.any():
        classified["unresolved beyond m=7"] += weight*int(live.sum())
        i,j = np.argwhere(live)[0]
        examples.setdefault(("unresolved",7),(A,trees[j],twists[actions[ids[i]]]))

assert sum(classified.values())==comb(23,8)*432*81
assert sum(classified.values())-classified["anchored at m=2"]==16796160
print("extension classification, labeled triples:",dict(classified))
print("no closed walk at each separately tested m (3|m is not admissible):",dict(no_walk))
print("examples if any (A,D row-major, U):",examples)
```
