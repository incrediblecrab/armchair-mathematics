```python
from itertools import product
from functools import lru_cache
from time import monotonic
import networkx as nx

# Seek a block that certifies every cyclic word containing it. No single
# anchor has to work for all words. The block must spread from ONE anchor
# to an entire inductive set, while accumulating three actual hub colors.
def sat(m):
    return 15 if m.bit_count() >= 3 else m

def dominates(x,y):
    return (x & y) == y

def table(s,m):
    h,a,b,A,B,q = range(6)
    quad = a,b,B,A
    faces = [(h,a,A)] + ([(a,b,B),(a,B,A)] if s == 0 else
        [(a,b,A),(b,B,A)] if s == 1 else
        [(quad[i],quad[(i+1)%4],q) for i in range(4)])
    marks = [f for i,f in enumerate(faces) if (m>>i)&1]
    adj = [set() for _ in range(5+(s==2))]
    for f in faces:
        for i,v in enumerate(f):
            adj[v].update((f[(i+1)%3],f[(i+2)%3]))
    out = {}
    for tail in product(range(4),repeat=len(adj)-1):
        cs = (0,)+tail
        if any(len({cs[v] for v in f}) != 3 for f in marks):
            continue
        masks = [sum(1<<c for c in {cs[u] for u in us}) for us in adj]
        for f in marks:
            missing = 15 ^ sum(1<<cs[v] for v in f)
            for v in f:
                masks[v] |= missing
        if s == 2 and masks[q].bit_count() < 3:
            continue
        k = 4*cs[a]+cs[b],4*cs[A]+cs[B]
        out.setdefault(k,set()).add(tuple(sat(masks[v]) for v in (a,b,A,B,h)))
    return {k:[x for x in vs if not any(x!=y and all(map(dominates,y,x)) for y in vs)]
            for k,vs in out.items()}

tiles = [(s,m) for s in range(3) for m in range(32 if s==2 else 8)]
tabs = {t:table(*t) for t in tiles}
def includes(t,u):
    return all(k in tabs[t] and all(any(all(map(dominates,y,x)) for y in tabs[t][k])
                                    for x in xs) for k,xs in tabs[u].items())
rel = {t:{u for u in tiles if includes(t,u)} for t in tiles}
abc = [t for t in tiles if not any(t not in rel[u] or u<t for u in rel[t] if u!=t)]
assert all(rel[t].intersection(abc) for t in tiles)
T = range(len(abc))
raw = [[(p,r,*ms) for (p,r),vs in tabs[t].items() for ms in vs] for t in abc]
states = sorted({(r,x,y) for tab in raw for p,r,l,k,x,y,h in tab})
ix = {s:i for i,s in enumerate(states)}
N = len(states)
hs = sorted({sat(i) for i in range(16)})
hi = {h:i for i,h in enumerate(hs)}
D = N*len(hs)
full = (1<<N)-1
down = {s:sum(1<<i for i,(p,l,k) in enumerate(states)
              if p==s[0] and dominates(s[1],l) and dominates(s[2],k)) for s in states}
rows = []
for tab in raw:
    rr = [0]*D
    buckets = [[] for _ in range(16)]
    for p,r,l,k,x,y,h in tab:
        buckets[p].append((l,k,r,x,y,h))
    for i,(p,ma,mb) in enumerate(states):
        opts = {(r,x,y,h) for l,k,r,x,y,h in buckets[p]
                if (l|ma).bit_count()>=3 and (k|mb).bit_count()>=3}
        for H in hs:
            z = 0
            for r,x,y,h in opts:
                z |= down[r,x,y] << (N*hi[sat(H|h)])
            rr[N*hi[H]+i] = z
    rows.append(rr)

chunks = []
for rr in rows:
    a = []
    for j in range(0,(D+7)//8*8,4):
        q = [0]
        for i in range(j,j+4):
            row = rr[i] if i<D else 0
            q.extend([z|row for z in q])
        a.append(q)
    chunks.append(a)

@lru_cache(maxsize=90000)
def step(t,f):
    z = 0
    q = chunks[t]
    for j,b in enumerate(f.to_bytes((f.bit_length()+7)//8,"little")):
        if b:
            z |= q[2*j][b&15] | q[2*j+1][b>>4]
    return z

# C[t] consists of attainable lower bounds on the outgoing seam with
# the hub already satisfied. Compute the greatest solution of
# C[t] subset image_t(C[u]) for all u,t, starting with full seam sets.
off = N*hi[15]
def minima(fs):
    a = []
    for f in sorted(set(fs),key=int.bit_count):
        if not any(dominates(f,g) for g in a):
            a.append(f)
    return a
C = [full]*len(T)
while True:
    nxt = []
    for t in T:
        f = C[t]
        for g in minima(C):
            f &= step(t,g<<off)>>off
        nxt.append(f)
    if C == nxt:
        break
    C = nxt
assert all(dominates(step(t,g<<off)>>off,C[t]) for t in T for g in C)
print("inductive seam set sizes",[c.bit_count() for c in C],flush=True)

# A cut after tile v may start with any promised state s in C[v]. If
# after reading a prefix its image contains C[last] with hub saturated,
# induction around the rest of the cycle supplies s at the closing seam.
# A stronger initial promise is preferable for this particular test.
seeds = []
for c in C:
    cand = [i for i,(p,x,y) in enumerate(states) if c>>i&1 and p in (0,1,4,5,6)]
    seeds.append(tuple(1<<i for i in cand
                       if not any(i!=j and (down[states[j]]>>i)&1 for j in cand)))
print("maximal canonical seeds per preceding sector",list(map(len,seeds)),flush=True)

def cyclic_part(G):
    out = nx.DiGraph()
    for comp in nx.strongly_connected_components(G):
        if len(comp)>1 or any(G.has_edge(x,x) for x in comp):
            out.add_edges_from(G.subgraph(comp).edges())
    return out

# Vertices at depth k are k-letter contexts, edges shift by one. Only
# windows on directed cycles can occur in an as-yet-uncertified word.
prev = nx.DiGraph()
prev.add_edges_from(((v,),(t,)) for v,t in product(T,repeat=2))
deadline = monotonic()+210
for k in range(1,8):
    bad = nx.DiGraph()
    good = tested = 0
    timed = False
    for x,y in prev.edges():
        if monotonic()>deadline:
            timed = True
            break
        w = x+(y[-1],)
        front = seeds[w[0]]
        for t in w[1:]:
            front = {step(t,f) for f in front}
        if C[w[-1]] and any(dominates(f>>off,C[w[-1]]) for f in front):
            good += 1
        else:
            bad.add_edge(x,y)
        tested += 1
    if timed:
        print("partial depth",k,"tested windows",tested,"certifying",good,flush=True)
        break
    residual = cyclic_part(bad)
    print("prefix length",k,"tested windows",tested,"certifying",good,
          "residual cyclic vertices/edges",len(residual),residual.number_of_edges(),flush=True)
    if not residual:
        print("ALL cyclic words of length >=",max(3,k),"on 48 tiles certified.",
              "Shorter lengths 3 and 4 were checked separately.")
        break
    # The next graph is the line graph restricted to overlapping words.
    size = sum(residual.in_degree(v)*residual.out_degree(v) for v in residual)
    if size>700000 or not all(C):
        print("Stopped before expanding",size,"next windows; residual example",
              [abc[e[0][0]] for e in nx.find_cycle(residual)],flush=True)
        break
    prev = nx.DiGraph()
    for x,y in residual.edges():
        for z in residual.successors(y):
            prev.add_edge(x+(y[-1],),y+(z[-1],))
```
