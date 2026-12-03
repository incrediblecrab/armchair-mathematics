```python
from itertools import product
from functools import lru_cache
from time import monotonic
import networkx as nx

# Same 12 explicitly defined sectors as in turns 2-3. A failed anchor need
# not work at every cut: allow the anchor to depend on the first/last tiles.
start_time = monotonic()
def sat(m):
    return 15 if m.bit_count() >= 3 else m

def records(t):
    shape, flags = divmod(t, 4)
    h,a,b,A,B,q = range(6)
    quad = (a,b,B,A)
    strip = ([(a,b,B),(a,B,A)] if shape == 0 else
             [(a,b,A),(b,B,A)] if shape == 1 else
             [(quad[k],quad[(k+1)%4],q) for k in range(4)])
    faces = [(h,a,A)] + strip
    marks = ([faces[0]] if flags & 2 else []) + (strip if flags & 1 else [])
    nb = 5 + (shape == 2)
    adj = [set() for _ in range(nb)]
    for f in faces:
        for i,v in enumerate(f):
            adj[v].update((f[(i+1)%3],f[(i+2)%3]))
    out = set()
    for cs in product(range(4), repeat=nb-1):
        col = (0,) + cs
        if any(len({col[v] for v in f}) != 3 for f in marks):
            continue
        base = [sum(1 << c for c in {col[u] for u in vs}) for vs in adj]
        for gs in product(range(4), repeat=len(marks)):
            m = base.copy()
            for f,c in zip(marks,gs):
                for v in f:
                    m[v] |= 1 << c
            if shape == 2 and m[q].bit_count() < 3:
                continue
            out.add((4*col[a]+col[b],4*col[A]+col[B],
                     *(sat(m[v]) for v in (a,b,A,B,h))))
    return out

tabs = [records(t) for t in range(12)]
basic = [(6,x,y) for x in (5,15) for y in (3,6,10,15)]
canon = {0,1,4,5,6}  # ordered rung colors up to permutations fixing hub 0
weak = [(p,1 | (1 << (p%4)),1 << (p//4)) for p in sorted(canon)]
states = sorted(set(basic+weak) | {(r,x,y) for tab in tabs for p,r,l,k,x,y,h in tab})
ix = {s:i for i,s in enumerate(states)}
N = len(states)
hs = sorted({sat(i) for i in range(16)})
hi = {h:i for i,h in enumerate(hs)}
D = N*len(hs)
anchors = list(dict.fromkeys(basic+weak+[s for s in states if s[0] in canon]))

# Store downward-closed sets of attainable lower bounds. This loses no
# existential returns: larger actual masks can only help every subsequent
# union. Rung colors themselves must always agree exactly.
down = {}
for r,x,y in states:
    lo = sum(1 << j for j,(p,l,k) in enumerate(states)
             if p == r and (l & x) == l and (k & y) == k)
    for H in hs:
        down[r,x,y,H] = sum(lo << (N*hi[K]) for K in hs if (K & H) == K)

rows = []
for tab in tabs:
    byp = [[] for _ in range(16)]
    for p,r,l,k,x,y,h in tab:
        byp[p].append((l,k,r,x,y,h))
    rr = [0]*D
    for i,(p,ma,mb) in enumerate(states):
        opts = {(r,x,y,h) for l,k,r,x,y,h in byp[p]
                if (l|ma).bit_count() >= 3 and (k|mb).bit_count() >= 3}
        for H in hs:
            z = 0
            for r,x,y,h in opts:
                z |= down[r,x,y,sat(H|h)]
            rr[hi[H]*N+i] = z
    rows.append(rr)

# Precompute four-bit chunks for fast exact relational images.
chunks = []
for rr in rows:
    chunks_t = []
    for j in range(0, ((D+7)//8)*8, 4):
        q = [0]
        for i in range(j,j+4):
            bitrow = rr[i] if i < D else 0
            q += [z | bitrow for z in q]
        chunks_t.append(q)
    chunks.append(chunks_t)

@lru_cache(maxsize=24000)
def step(t,f):
    qs = chunks[t]
    z = 0
    for j,b in enumerate(f.to_bytes((f.bit_length()+7)//8, "little")):
        if b:
            z |= qs[2*j][b&15] | qs[2*j+1][b>>4]
    return z

def minima(fs):
    out = []
    for f in sorted(set(fs),key=int.bit_count):
        if not any((g & f) == g for g in out):
            out.append(f)
    return out

# A pair (first,last) is certified only if this anchor works for EVERY
# nonempty intervening word, not just for the tested four-letter words.
remaining = set(product(range(12), repeat=2))
cert = {}
largest = 0
skipped = 0
for anchor in anchors:
    seed = ix[anchor]
    ret = 1 << (hi[15]*N+seed)
    good = [sum(1 << j for j,z in enumerate(rr) if z & ret) for rr in rows]
    gained = 0
    for first in range(12):
        if monotonic()-start_time > 240:
            break
        lasts = {u for t,u in remaining if t == first}
        if not lasts:
            continue
        after_first = rows[first][hi[0]*N+seed]
        F = minima(step(v,after_first) for v in range(12))
        while True:
            lasts = {u for u in lasts if all(f & good[u] for f in F)}
            if not lasts:
                break
            largest = max(largest,len(F))
            if len(F) > 160 or monotonic()-start_time > 240:
                skipped += 1
                break
            # A fixed upward closure is an induction certificate for
            # arbitrary additional middle letters, by monotonicity of step.
            nxt = minima(F+[step(v,f) for f in F for v in range(12)])
            if set(nxt) == set(F):
                for u in lasts:
                    remaining.remove((first,u))
                    cert[first,u] = (anchor,len(F))
                gained += len(lasts)
                break
            F = nxt
    if gained:
        print("anchor",anchor,"new ordered end pairs",gained,
              "remaining",len(remaining),flush=True)
    bad = nx.DiGraph()
    bad.add_edges_from((last,first) for first,last in remaining)
    if nx.is_directed_acyclic_graph(bad) or monotonic()-start_time > 240:
        break

print("certified ordered end pairs",len(cert),"/ 144; largest antichain",largest,
      "skipped searches",skipped)
print("uncertified (first,last)",sorted(remaining))
if nx.is_directed_acyclic_graph(bad):
    print("ALL cyclic words of length >=3 certified: every cycle has a certified cut.")
else:
    print("Uncertified cyclic transitions remain; example transition cycle",
          nx.find_cycle(bad),"(NOT an UNSAT witness).")
```
