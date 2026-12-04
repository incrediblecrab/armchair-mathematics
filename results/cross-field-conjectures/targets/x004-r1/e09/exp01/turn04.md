```python
from collections import Counter, deque
from functools import lru_cache
import random
import networkx as nx

# Target the same down-and-back mechanism near all 16 ordinal near misses.
# Keep the original window and upper truthful placement. Vary only the
# 11 ordinary items, by zero, one, or two arbitrary transpositions.
M, FULL, X = 12, 4095, 1 << 11
ID = tuple(1 << j for j in range(M))
seeds = {1:(1,93,117,176), 3:(118,125,164,176,195,228,255),
         5:(94,109,115,213,234)}
rng = random.Random(31512)
ps, seen = [], set()
while len(ps) < 256:
    p = tuple(rng.sample(range(11), 11))
    if p not in seen:
        seen.add(p)
        ps.append(p)

def transpositions(p):
    t = list(p)
    for i in range(11):
        for j in range(i):
            t[i], t[j] = t[j], t[i]
            yield tuple(t)
            t[i], t[j] = t[j], t[i]

def ball(p):
    first = set(transpositions(p))
    out = first | {p}
    for t in first:
        out.update(transpositions(t))
    return out

@lru_cache(maxsize=32768)
def adj(r):
    return tuple(r[:c]+(r[c+1],r[c])+r[c+2:] for c in range(11))

@lru_cache(maxsize=131072)
def rr(a,b):
    # A cut can first change play only if the upper endpoint is picked
    # by its owner while the lower endpoint is still available.
    rem = FULL
    own = p = q = ca = cb = 0
    for _ in range(6):
        while not a[p] & rem:
            p += 1
        g = a[p]
        own |= g
        rem ^= g
        if p < 11 and a[p+1] & rem:
            ca |= 1 << p
        p += 1
        while not b[q] & rem:
            q += 1
        rem ^= b[q]
        if q < 11 and b[q+1] & rem:
            cb |= 1 << q
        q += 1
    return own, ca, cb

# Pack exact prefix counts into nibbles. Each count is 0..6, so
# 8+countA-countB never borrows from or carries into another nibble.
G = sum(8 << (4*h) for h in range(11))
CODES = tuple(sum(1 << (4*h) for h in range(j,11)) for j in range(12))
def ge(s,t):
    return ((G+s-t) & G) == G

def sigfun(r):
    code = dict(zip(r,CODES))
    memo = {0:0}
    def sig(mask):
        if mask not in memo:
            z = mask & -mask
            memo[mask] = code[z] + sig(mask ^ z)
        return memo[mask]
    return sig

sig1 = sigfun(ID)
def run(k,p):
    b = tuple(1 << g for g in p)
    root = ID, b[:k-1]+(X,)+b[k-1:]
    sig2 = sigfun(root[1])
    states, ids, edges, up_edges = [root], {root:0}, [], []
    nd = 0
    for u,(a,b) in enumerate(states):
        base, ca, cb = rr(a,b)
        assert not base & X
        row = []
        for i,cur,cuts,old,sig in ((0,a,ca,base,sig1),(1,b,cb,FULL^base,sig2)):
            stay = sig(old)
            alternatives = {stay}
            candidates = []
            while cuts:
                bit = cuts & -cuts
                cuts ^= bit
                c = bit.bit_length()-1
                t = adj(cur)[c]
                nxt = (a,t) if i else (t,b)
                z = rr(*nxt)[0]
                new = FULL^z if i else z
                if new == old:
                    continue
                score = sig(new)
                alternatives.add(score)  # includes cuts moving x OUT of the window
                if ge(stay,score):
                    continue
                touches = X in (cur[c],cur[c+1])
                if i and touches and c != k-1:
                    continue
                assert i or not touches
                d = (1 if cur[c] == X else -1) if i and touches else 0
                candidates.append((score,nxt,c,d))
            for score,nxt,c,d in candidates:
                if any(s != score and ge(s,score) for s in alternatives):
                    continue
                v = ids.get(nxt)
                if v is None:
                    v = ids[nxt] = len(states)
                    states.append(nxt)
                row.append((v,i+1,c+1,d))
                if d == -1:
                    up_edges.append((u,v))
                nd += d == 1
        edges.append(row)

    spanning, path = [], None
    if up_edges:
        graph = nx.DiGraph()
        graph.add_nodes_from(range(len(states)))
        graph.add_edges_from((u,v) for u,row in enumerate(edges) for v,_,_,_ in row)
        for cc in nx.strongly_connected_components(graph):
            if len(cc)>1 and len({states[u][1].index(X) for u in cc})==2:
                spanning.append(len(cc))
        # BFS to the first up. An up entails a preceding down because truth is upper.
        q, prev = deque([0]), {0:None}
        while q and path is None:
            u = q.popleft()
            for v,agent,cut,d in edges[u]:
                if d == -1:
                    path = [(agent,cut)]
                    while prev[u] is not None:
                        u,step = prev[u]
                        path.append(step)
                    path = tuple(reversed(path))
                    break
                if v not in prev:
                    prev[v] = (u,(agent,cut))
                    q.append(v)
        assert path is not None
    return len(states),sum(map(len,edges)),nd,len(up_edges),spanning,path

all_candidates = []
for k,samples in seeds.items():
    truths = set()
    for s in samples:
        truths.update(ball(ps[s]))
    stats = Counter()
    for p in sorted(truths):
        n,e,d,u,sp,path = run(k,p)
        stats.update(truths=1,profiles=n,edges=e,down_edges=d,up_edges=u,
                     truths_down=int(d>0),truths_down_then_up=int(u>0),
                     spanning_SCCs=len(sp))
        if path:
            all_candidates.append((len(path),k,p,path))
        if sp:
            print("SPANNING SCC: window upper slot, ordinary truth, sizes",k,p,sp,flush=True)
    print("upper slot",k,"full-menu dominance-pruned totals",dict(stats),flush=True)

print("Number of additional-prefix candidates:",len(all_candidates))
print("Shortest candidates (length,k,ordinary truth,one-based moves):")
for row in sorted(all_candidates)[:12]:
    print(row)
```
