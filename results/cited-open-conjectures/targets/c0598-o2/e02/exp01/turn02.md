```python
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import numpy as np

V = range(20)
X = range(6, 20)
U = (1 << 20) - 1
def rot(v):
    start, size = (0,6) if v < 6 else (6,2) if v < 8 else (8,6) if v < 14 else (14,6)
    return start + (v-start+1) % size

def orbit(t):
    out = set()
    while t not in out:
        out.add(t)
        t = tuple(sorted(map(rot,t)))
    return sorted(out)

groups = [orbit(e) for e in combinations(X,2) if e == min(orbit(e))]
index = {e:i for i,g in enumerate(groups) for e in g}
reps = [t for t in combinations(V,3) if t == min(orbit(t))]
M = 2**len(groups)
assert M == 131072 and len(index) == 91
ALL = (1 << M)-1
on = [(ALL // ((1 << (1<<i)) + 1)) << (1<<i) for i in range(len(groups))]

def link(a,u,v):
    a[u] |= 1<<v
    a[v] |= 1<<u

def base(b,c):
    a = [0]*20
    for i in range(6):
        link(a,i,(i+1)%6)
    B = {"F":(0,1,3),"2":(1,3),"3":(0,3)}[b]
    C = {"F":(0,1,4),"2":(0,4),"3":(1,4)}[c]
    for s,n,deltas in ((6,2,(0,2,4)),(8,6,B),(14,6,C)):
        for j in range(n):
            for d in deltas:
                link(a,s+j,(j+d)%6)
    return a

def graph(a,m):
    a = a.copy()
    for i,g in enumerate(groups):
        if m >> i & 1:
            for u,v in g:
                link(a,u,v)
    return a

def undominated(a):
    keep = ALL
    for t in reps:
        fixed = 0
        for u in t:
            fixed |= a[u] | (1<<u)
        if fixed & 63 != 63:
            continue
        dom = ALL
        for v in X:
            if not (fixed >> v & 1):
                hit = 0
                for u in t:
                    if u >= 6:
                        hit |= on[index[tuple(sorted((u,v)))]]
                dom &= hit
                if not dom:
                    break
        keep &= ~dom
    return keep

def path(a):
    def dfs(p,allow):
        u = p[-1]
        cand = a[u] & allow
        rest = allow & ~a[u]
        while cand:
            bit = cand & -cand
            cand ^= bit
            q = p + (bit.bit_length()-1,)
            if len(q) == 6:
                return q
            witness = dfs(q,rest)
            if witness:
                return witness
    for u in V:
        witness = dfs((u,), U ^ (1<<u))
        if witness:
            return witness

def survivors(a):
    pending = undominated(a)
    while pending:
        low = pending & -pending
        m = low.bit_length()-1
        g = graph(a,m)
        p = path(g)
        if p is None:
            pending ^= low
            yield m,g
        else:
            assert len(set(p)) == 6 and all(
                bool(g[p[i]] >> p[j] & 1) == (j == i+1)
                for i,j in combinations(range(6),2))
            same = ALL
            for e in combinations(sorted(v for v in p if v >= 6),2):
                k = index[e]
                same &= on[k] if m >> k & 1 else ~on[k]
            assert same & low
            pending &= ~same

def domination(cl):
    for k in range(3,21):
        for t in combinations(V,k):
            s = 0
            for u in t:
                s |= cl[u]
            if s == U:
                return k

def game(cl,k):
    # Ordered cop axes include repetitions; permuting axes only relabels cops.
    closed = np.array(cl,dtype=np.uint32)
    dest = [np.array([v for v in V if z >> v & 1]) for z in cl]
    R = np.full((20,)*k,U,dtype=np.uint32)
    for i in range(k):
        R &= ~closed.reshape((1,)*i + (20,) + (1,)*(k-1-i))
    tbl = np.zeros((2,1024),dtype=np.uint32)
    for j in range(1,1024):
        h = j & -j
        u = h.bit_length()-1
        tbl[:,j] = tbl[:,j^h] | closed[[u,u+10]]
    times = np.zeros_like(R)
    turn = 1
    while True:
        times[(times == 0) & (R == 0)] = turn
        if not R.any():
            break
        # For each D, form union{N[s]: s in R(D)}. Intersect over
        # legal destinations of each cop in turn: exactly all C -> D.
        nxt = tbl[0,R & 1023] | tbl[1,R >> 10]
        for ax in range(k):
            a = np.moveaxis(nxt,ax,0)
            nxt = np.moveaxis(np.stack([np.bitwise_and.reduce(a[d],axis=0)
                                        for d in dest]),0,ax)
        nxt &= R
        if np.array_equal(nxt,R):
            break
        R = nxt
        turn += 1
    assert (times > 0).all() or not times.any()
    return times,R

counts = {}
hist = Counter()
common = np.zeros((20,20,20),dtype=np.uint32)
for b,c in product("F23",repeat=2):
    masks = []
    summary = Counter()
    for m,g in survivors(base(b,c)):
        masks.append(m)
        cl = [z | (1<<i) for i,z in enumerate(g)]
        gamma = domination(cl)
        assert gamma >= 4
        t3,R = game(cl,3)
        if R.any():
            sizes = [int(R[t]).bit_count() for t in combinations_with_replacement(V,3)]
            print("COUNTEREXAMPLE:",b+c,m,"safe-set min/max/sum:",min(sizes),max(sizes),sum(sizes),flush=True)
            cp = ">3"
        else:
            common = np.maximum(common,t3)
            t2,_ = game(cl,2)
            cp = 3 if not t2.any() else 2 if not game(cl,1)[0].any() else 1
        key = (gamma,cp,int(t3.min()),int(t3.max()))
        hist[key] += 1
        summary[key] += 1
    counts[b+c] = len(masks)
    print(b+c, "masks:",masks, "hist (gamma,c,best/worst initial capture turns with 3):",dict(summary),flush=True)
assert counts == {"FF":0,"F2":0,"F3":0,"2F":0,"22":0,"23":5,"3F":0,"32":5,"33":57}
print("ALL:",dict(hist))
z = int(common.min())
print("Best uniform starting triple for all three-cop wins:",next(t for t in combinations_with_replacement(V,3) if common[t]==z),"worst capture turn:",z)
```
