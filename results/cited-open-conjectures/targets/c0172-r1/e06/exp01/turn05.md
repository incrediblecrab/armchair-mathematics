```python
# Test full seam unions for the 3-, 4-, and 5-edge ports where a fixed
# "one side supplies three" template did not cover the previous corpus.
import itertools as it
import random
from collections import defaultdict, deque
from functools import lru_cache
import numpy as np

rng = random.Random(140405)
P = list(it.permutations((1, 2, 3)))
P = [(0,) + p for p in P]
I = (0, 1, 2, 3)
pop = np.array([i.bit_count() for i in range(16)], dtype=np.uint8)

def wheel(k):
    return [tuple(range(2, 2+k)), (2,)+tuple(range(k+1, 2, -1))] + [
        (2+(j+1)%k, 0, 2+(j-1)%k, 1) for j in range(k)]

def split(R, v, i, j):
    n = len(R)
    T = [list(row) for row in R] + [[]]
    r = list(R[v])
    a, b = r[i], r[j]
    T[v] = r[:i+1] + [n] + r[j:]
    T[n] = r[i:j+1] + [v]
    T[a].insert(T[a].index(v), n)
    T[b].insert(T[b].index(v)+1, n)
    for u in r[i+1:j]:
        T[u][T[u].index(v)] = n
    return list(map(tuple, T))

def check(R):
    assert sum(map(len, R)) == 6*len(R)-12
    for v, r in enumerate(R):
        assert len(set(r)) == len(r) >= 4 and v not in r
        for a,b in zip(r, r[1:]+r[:1]):
            assert R[a][(R[a].index(b)+1)%len(R[a])] == v

def sectors(R, d, t):
    rim = R[d]
    if len(rim) <= 2*t:
        return
    for i, h in enumerate(rim):
        for s in (1, -1):
            order = [h]
            for z in (s, -s):
                path = [rim[(i+z*j)%len(rim)] for j in range(t+1)]
                if any(v in R[u] for a,u in enumerate(path) for v in path[a+2:]):
                    break
                order.extend(path[1:])
            else:
                order.extend(sorted(set(range(len(R))) - set(order) - {d}))
                ix = {v:k for k,v in enumerate(order)}
                G = tuple(tuple(sorted(ix[u] for u in R[v] if u != d)) for v in order)
                assert min(map(len,G)) >= 3
                yield G

# Include every wheel with up to five free vertices and deletions in
# randomly split bipyramids, stratified by disk order and rim length.
def sample(t):
    hard, pools = [], defaultdict(dict)
    for k in range(2*t+1, min(14, 2*t+5)+1):
        hard.append(next(sectors(wheel(k), 0, t)))
    for rep in range(700):
        k = rng.randint(max(4,2*t-2), min(14,2*t+3))
        R = wheel(k)
        top = min(16, 2*t+7)
        while len(R) <= top:
            check(R)
            ds = [d for d in range(len(R)) if len(R[d]) > 2*t]
            if ds:
                d = rng.choice(ds)
                gg = list(sectors(R,d,t))
                if gg:
                    G = rng.choice(gg)
                    pools[(len(R), len(R[d]))][G] = None
            if len(R) == top:
                break
            v = rng.randrange(len(R))
            choices = [(i,j) for i in range(len(R[v]))
                       for j in range(i+2,len(R[v])) if j-i != len(R[v])-1]
            R = split(R,v,*rng.choice(choices))
    tail = []
    for D in pools.values():
        tail += rng.sample(list(D), min(16,len(D)))
    rng.shuffle(tail)
    return list(dict.fromkeys(hard+tail))

@lru_cache(maxsize=256)
def freeparts(G,t):
    b = 2*t+1
    nf = len(G)-b
    ix = np.arange(4**nf, dtype=np.uint32)
    colbits = [np.left_shift(np.uint8(1), ((ix>>(2*i))&3).astype(np.uint8))
               for i in range(nf)]
    masks, pinned = [], []
    for ns in G:
        m = np.zeros(len(ix),dtype=np.uint8)
        ps = []
        for u in ns:
            if u<b: ps.append(u)
            else: m |= colbits[u-b]
        masks.append(m)
        pinned.append(ps)
    return masks,pinned

@lru_cache(None)
def variables(k):
    full = (1 << (1<<k))-1
    V = []
    for j in range(k):
        a = (1<<(1<<j))-1
        z = a<<(1<<j)
        for h in range(j+1,k):
            z |= z<<(1<<h)
        V.append(z)
    return full,V

@lru_cache(maxsize=40000)
def cube(k, fail_left, fail_right):
    full,V = variables(k)
    a = full
    for j in range(k):
        if fail_left>>j&1: a &= full^V[j]
        if fail_right>>j&1: a &= V[j]
    return a

def normalize_pairs(w):
    # A seam passes exactly when every pair of colors is escaped. Ignore
    # pairs already escaped by neighbors on the shared path itself.
    t=len(w)-1
    out=[]
    for j in range(1,t+1):
        base=(1<<w[j-1]) | ((1<<w[j+1]) if j<t else 0)
        out.extend((j,q) for q in range(16) if q.bit_count()==2 and q&base==base)
    return out

def supported(G,w,p,qs,eligible):
    t=len(w)-1
    k=len(qs)
    masks,pinned=freeparts(G,t)
    c=w+tuple(p[x] for x in w[1:])
    def mask_at(v):
        z=0
        for u in pinned[v]: z |= 1<<c[u]
        return masks[v] | z
    ok=np.ones(len(masks[0]),dtype=bool)
    for v in range(2*t+1,len(G)):
        ok &= pop[mask_at(v)]>=3
    if not ok.any():
        return 0
    M=[None]+[mask_at(v)[ok] for v in range(1,2*t+1)]
    L=np.zeros(len(M[1]),dtype=np.uint32)
    R=L.copy()
    for b,(j,q) in enumerate(qs):
        pq=sum(1<<p[x] for x in range(4) if q>>x&1)
        L |= ((M[j] & (15^q))==0).astype(np.uint32)<<b
        R |= ((M[t+j] & (15^pq))==0).astype(np.uint32)<<b
    ix = (L&R)==0
    covered=0
    for pair in np.unique(L[ix] | (R[ix]<<k)).tolist():
        covered |= cube(k,pair&((1<<k)-1),pair>>k) & eligible
        if covered==eligible:
            break
    return covered

@lru_cache(None)
def language(steps):
    # A closed walk returns to its starting *labeling*, not just its
    # unlabeled word. Color 0 is fixed. Track actual hub-neighbor colors.
    A={I:{0:()}}
    cert={}
    for length in range(1,6):
        B=defaultdict(dict)
        for g,D in A.items():
            for z,p in enumerate(P):
                if not steps>>z&1:
                    continue
                h=tuple(g[p[c]] for c in I)
                for m,path in D.items():
                    B[h].setdefault(m|(1<<g[1])|(1<<h[1]),path+(z,))
        A=B
        if length>=3 and 14 in A.get(I,{}):
            cert[length]=A[I][14]
    return cert

def labelsets(masks):
    out={}
    for i in range(1<<len(masks)):
        if not i or len(language(i))!=3:
            continue
        inter=-1
        for z,T in enumerate(masks):
            if i>>z&1: inter &= T
        if inter:
            out[i]=inter
    return out

for t in (3,4,5):
    corpus=sample(t)
    print("port edges",t,"sample",len(corpus),
          "disk orders",sorted({len(G) for G in corpus}), flush=True)
    words=[]
    for suffix in it.product(range(4),repeat=t-1):
        w=(0,1)+suffix
        if not w[-1] or any(w[j]==w[j-2] for j in range(2,t+1)):continue
        if 3 in w and (2 not in w or w.index(3)<w.index(2)):continue
        words.append(w)
    words.sort(key=lambda w:(len(set(w)),w))
    solved=False
    deepest=(0,None)
    for w in words:
        qs=normalize_pairs(w)
        full,_=variables(len(qs))
        masks=[full if p[w[-1]]!=w[-1] else 0 for p in P]
        for tested,G in enumerate(corpus,1):
            masks=[supported(G,w,p,qs,T) if T else 0 for p,T in zip(P,masks)]
            good=labelsets(masks)
            if not good:break
            if tested>deepest[0]:deepest=(tested,w)
        else:
            steps,T=min(good.items(),key=lambda z:(z[0].bit_count(),z[0]))
            state=(T&-T).bit_length()-1
            print("full-union sample certificate",w,"left escape obligations",
                  [(j,hex(q)) for b,(j,q) in enumerate(qs) if state>>b&1],
                  "right = complement within",qs,
                  "steps",[p for z,p in enumerate(P) if steps>>z&1],
                  "cycles",{k:[P[z][1:] for z in path] for k,path in language(steps).items()},
                  flush=True)
            solved=True
            break
    if not solved:
        print("no single template in restricted word set; best prefix",deepest,
              "words exhausted",len(words),flush=True)
    freeparts.cache_clear()
```
