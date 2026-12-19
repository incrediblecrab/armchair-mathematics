```python
from collections import Counter, deque
from functools import lru_cache
from random import Random

SEED = 3151112
rng = Random(SEED)
m = 11
identity = bytes(range(m))
bits = tuple(1 << x for x in range(m))

def rr(p, q):
    a = b = used = own = 0
    for t in range(m):
        if t & 1:
            while used & bits[q[b]]:
                b += 1
            g = bits[q[b]]
            b += 1
        else:
            while used & bits[p[a]]:
                a += 1
            g = bits[p[a]]
            a += 1
            own |= g
        used |= g
    return own

@lru_cache(maxsize=16384)
def swaps(p):
    return tuple(p[:j] + p[j:j+2][::-1] + p[j+2:] for j in range(m-1))

@lru_cache(maxsize=16384)
def inv(p):
    return sum(1 << (x*m+y) for j,x in enumerate(p) for y in p[j+1:] if x > y)

def graph(q):
    truth = (identity, q)
    # A nibble per true prefix. Counts are <= 6, so the guard bit never
    # carries or borrows across a nibble when taking a guarded difference.
    guard = sum(8 << (4*j) for j in range(m-1))
    unit = [[0]*m for _ in range(2)]
    for i, row in enumerate(truth):
        for j,x in enumerate(row):
            unit[i][x] = sum(1 << (4*h) for h in range(j,m-1))
    @lru_cache(None)
    def packed(i, mask):
        return sum(u for x,u in enumerate(unit[i]) if mask & bits[x])
    alloc = lru_cache(None)(rr)
    states = [truth]
    ids = {truth:0}
    out, bundles = [], []
    for p,r in states:
        old = alloc(p,r)
        bundles.append(old)
        dst = []
        for i,row in enumerate((p,r)):
            before = packed(i,old)
            for s in swaps(row):
                z = (p,s) if i else (s,r)
                new = alloc(*z)
                if old == new:
                    continue
                after = packed(i,new)
                # Agent 2 owns the complement of the stored bundle.
                delta = before-after if i else after-before
                if not (guard & ~(guard-delta)):
                    continue
                k = ids.get(z)
                if k is None:
                    k = ids[z] = len(states)
                    states.append(z)
                dst.append(k)
        out.append(dst)
    return states, out, bundles

def inspect(q):
    states, out, bundles = graph(q)
    n = len(states)
    indeg = [0]*n
    for js in out:
        for j in js:
            indeg[j] += 1
    queue = deque(i for i,d in enumerate(indeg) if not d)
    topo = []
    while queue:
        v = queue.popleft()
        topo.append(v)
        for w in out[v]:
            indeg[w] -= 1
            if not indeg[w]:
                queue.append(w)
    assert len(topo) == n, ("11-item SCC needs investigation", list(q))
    # anc[v][s] is the maximum directed path length s -> v, not the
    # difference in the two vertices' depths from truth.
    anc = [{} for _ in states]
    signatures = [(inv(a),inv(b)) for a,b in states]
    best = None
    longest = eligible = 0
    for v in topo:
        av = anc[v]
        av[v] = 0
        for s,L in av.items():
            longest = max(longest,L)
            if L < 9:
                continue
            eligible += 1
            a,b = signatures[s]
            c,e = signatures[v]
            d = (a^c).bit_count() + (b^e).bit_count()
            key = (d, int(bundles[s] == bundles[v]), -L, s, v)
            if best is None or key < best:
                best = key
        for w in out[v]:
            aw = anc[w]
            for s,L in av.items():
                if L+1 > aw.get(s,-1):
                    aw[s] = L+1
        anc[v] = None
    record = None
    if best is not None:
        d,same,negL,s,v = best
        record = (d,same,negL,q,states[s],states[v],bundles[s],bundles[v])
    return n,sum(map(len,out)),longest,eligible,record

seen = set()
records = []
hist = Counter()
V = E = pairs = Lmax = 0
while len(seen) < 2048:
    q = bytes(rng.sample(range(m),m))
    if q in seen:
        continue
    seen.add(q)
    n,e,L,k,r = inspect(q)
    V += n
    E += e
    pairs += k
    Lmax = max(Lmax,L)
    if r is not None:
        records.append(r)
        hist[r[:2]] += 1

print("seed, truths, V, E, longest, eligible directed endpoint pairs:",
      SEED,len(seen),V,E,Lmax,pairs)
print("qualifying truths:",len(records),"histogram (minimum distance, same allocation):",
      sorted(hist.items()))
for d,same,negL,q,S,T,bs,bt in sorted(records)[:8]:
    print("q =",tuple(q),"distance =",d,"same =",same,"length =",-negL,
          "S =",tuple(map(tuple,S)),"T =",tuple(map(tuple,T)),
          "agent1 masks =",bs,bt)
```
