```python
from itertools import product
from functools import lru_cache
from collections import Counter
import networkx as nx

# All 48 independent face-markings from turn 6. Look for an all-length
# certificate, using an invariant indexed by the last interior sector.
def sat(m):
    return 15 if m.bit_count() >= 3 else m

def dominates(a,b):
    return all((x & y) == y for x,y in zip(a,b))

def sector(s,m):
    h,a,b,A,B,q = range(6)
    quad = a,b,B,A
    faces = [(h,a,A)] + ([(a,b,B),(a,B,A)] if s == 0 else
        [(a,b,A),(b,B,A)] if s == 1 else
        [(quad[i],quad[(i+1)%4],q) for i in range(4)])
    marks = [f for i,f in enumerate(faces) if m >> i & 1]
    n = 5 + int(s == 2)
    adj = [set() for _ in range(n)]
    for f in faces:
        for i,v in enumerate(f):
            adj[v].update((f[(i+1)%3],f[(i+2)%3]))
    tab = {}
    for cs in product(range(4),repeat=n-1):
        col = (0,) + cs
        if any(len({col[v] for v in f}) != 3 for f in marks):
            continue
        masks = [sum(1<<c for c in {col[u] for u in us}) for us in adj]
        for f in marks:
            missing = 15 ^ sum(1<<col[v] for v in f)
            for v in f:
                masks[v] |= missing
        if s == 2 and masks[q].bit_count() < 3:
            continue
        key = 4*col[a]+col[b],4*col[A]+col[B]
        tab.setdefault(key,set()).add(tuple(sat(masks[v]) for v in (a,b,A,B,h)))
    return {k:[x for x in vs if not any(x != y and dominates(y,x) for y in vs)]
            for k,vs in tab.items()}

tiles = [(s,m) for s in range(3) for m in range(32 if s==2 else 8)]
tabs = {t:sector(*t) for t in tiles}
def includes(big,small):
    return all(k in big and all(any(dominates(y,x) for y in big[k]) for x in xs)
               for k,xs in small.items())
rel = {t:{u for u in tiles if includes(tabs[t],tabs[u])} for t in tiles}
alphabet = [t for t in tiles if not any(t not in rel[u] or u<t
                                        for u in rel[t] if u!=t)]
assert all(rel[t].intersection(alphabet) for t in tiles)
T = len(alphabet)
ts = range(T)
raw = [[(p,r,*ms) for (p,r),vs in tabs[t].items() for ms in vs] for t in alphabet]

canon = (0,1,4,5,6)
first_anchors = [(6,x,y) for x in (5,15) for y in (3,6,10,15)]
weak = [(p,1 | (1 << (p%4)),1 << (p//4)) for p in canon]
states = sorted(set(first_anchors+weak) | {(r,x,y) for tab in raw for p,r,l,k,x,y,h in tab})
anchors = list(dict.fromkeys(first_anchors+weak+[s for s in states if s[0] in canon]))
ix = {s:i for i,s in enumerate(states)}
N = len(states)
hs = sorted({sat(i) for i in range(16)})
hi = {h:i for i,h in enumerate(hs)}
D = N*len(hs)
down = {}
for r,x,y in states:
    lo = sum(1<<j for j,(p,l,k) in enumerate(states)
             if p == r and (l&x) == l and (k&y) == k)
    for H in hs:
        down[r,x,y,H] = sum(lo << (N*hi[K]) for K in hs if (K&H) == K)

rows = []
for tab in raw:
    rr = [0]*D
    buckets = [[] for _ in range(16)]
    for p,r,l,k,x,y,h in tab:
        buckets[p].append((l,k,r,x,y,h))
    for i,(p,ma,mb) in enumerate(states):
        opts = {(r,x,y,h) for l,k,r,x,y,h in buckets[p]
                if (l|ma).bit_count() >= 3 and (k|mb).bit_count() >= 3}
        for H in hs:
            z = 0
            for r,x,y,h in opts:
                z |= down[r,x,y,sat(H|h)]
            rr[hi[H]*N+i] = z
    rows.append(rr)

chunks = []
for rr in rows:
    chunks_t = []
    for j in range(0,(D+7)//8*8,4):
        q = [0]
        for i in range(j,j+4):
            bitrow = rr[i] if i < D else 0
            q += [z | bitrow for z in q]
        chunks_t.append(q)
    chunks.append(chunks_t)

@lru_cache(maxsize=80000)
def step(t,f):
    qs = chunks[t]
    z = 0
    for j,b in enumerate(f.to_bytes((f.bit_length()+7)//8,"little")):
        if b:
            z |= qs[2*j][b&15] | qs[2*j+1][b>>4]
    return z

def minima(seq):
    out = []
    for f in sorted(set(seq),key=int.bit_count):
        if not any((g&f)==g for g in out):
            out.append(f)
    return out

# X[v] is guaranteed attainable (as lower bounds) after every admissible
# interior word whose last letter is v. Intersect successor sets, NEVER
# union witnesses from different words. At a fixed point X is inductive.
def inner_invariant(X):
    while True:
        mins = minima(X)
        new = []
        for u,f in enumerate(X):
            for g in mins:
                f &= step(u,g)
                if not f:
                    break
            new.append(f)
        if new == X or not all(new):
            return new if new == X else [0]*T
        X = new

remaining = set(product(ts,repeat=2))
cert = {}
for anchor in anchors:
    seed = ix[anchor]
    ret = 1 << (hi[15]*N+seed)
    good = [sum(1 << j for j,z in enumerate(rr) if z & ret) for rr in rows]
    gained = 0
    for first in ts:
        lasts = [u for u in ts if (first,u) in remaining]
        if not lasts:
            continue
        after = rows[first][hi[0]*N+seed]
        one = [step(v,after) for v in ts]
        lasts = [u for u in lasts if all(f & good[u] for f in one)]
        if not lasts:
            continue
        X = inner_invariant(one)
        if not all(X):
            continue
        # Independently check the claimed inductive invariant.
        assert all((f & g)==f for f,g in zip(X,one))
        assert all((f & step(u,g)) == f for u,f in enumerate(X) for g in minima(X))
        for u in lasts:
            if all(f & good[u] for f in X):
                remaining.remove((first,u))
                cert[first,u] = anchor
                gained += 1
    if gained:
        print("anchor",anchor,"new end pairs",gained,"remaining",len(remaining),flush=True)
    dg = nx.DiGraph()
    dg.add_edges_from((last,first) for first,last in remaining)
    if nx.is_directed_acyclic_graph(dg):
        break
print("minimal sector alphabet",alphabet,"cut states",N)
print("certified ordered end pairs",len(cert),"/",T*T)
if nx.is_directed_acyclic_graph(dg):
    print("ALL 48-sector cyclic words of EVERY length >=3 certified.",
          "Topological ordering of uncertified transitions:",
          [alphabet[i] for i in nx.topological_sort(dg)])
else:
    scc = [sorted(c) for c in nx.strongly_connected_components(dg)
           if len(c)>1 or any(dg.has_edge(x,x) for x in c)]
    print("cyclic uncertified components",[[alphabet[i] for i in c] for c in scc])
    print("uncertified transitions inside those components",
          [(alphabet[u],alphabet[v]) for c in scc for u in c for v in c if dg.has_edge(u,v)])
```
